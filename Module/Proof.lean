import Lean

namespace AtlasResilience

universe u v

/-- Chart coordinates agree on overlaps by translations, an affine form of smooth compatibility. -/
structure Atlas (C : Type u) (P : Type v) where
  contains : C → P → Prop
  coordinate : C → P → Int
  displacement : C → C → Int
  cover : ∀ p, ∃ c, contains c p
  affine : ∀ c d p, contains c p → contains d p →
    coordinate d p = coordinate c p + displacement c d

def Overlap {C : Type u} {P : Type v} (A : Atlas C P) (c d : C) : Prop :=
  ∃ p, A.contains c p ∧ A.contains d p

def Broken {C : Type u} (a b x y : C) : Prop :=
  (x = a ∧ y = b) ∨ (x = b ∧ y = a)

def Alive {C : Type u} {P : Type v} (A : Atlas C P)
    (a b x y : C) : Prop :=
  Overlap A x y ∧ ¬ Broken a b x y

inductive Route {C : Type u} (E : C → C → Prop) : C → C → Prop where
  | refl (x : C) : Route E x x
  | cons {x y z : C} : E x y → Route E y z → Route E x z

private theorem broken_flip {C : Type u} {a b x y : C}
    (h : Broken a b x y) : Broken a b y x := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inr ⟨h₂, h₁⟩
  · exact Or.inl ⟨h₂, h₁⟩

private theorem broken_ends {C : Type u} {a b x y z : C}
    (h : Broken a b x y) (k : Broken a b x z) : z = x ∨ z = y := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rcases k with ⟨_, hz⟩ | ⟨_, hz⟩
    · exact Or.inr (hz.trans hy.symm)
    · exact Or.inl (hz.trans hx.symm)
  · rcases k with ⟨_, hz⟩ | ⟨_, hz⟩
    · exact Or.inl (hz.trans hx.symm)
    · exact Or.inr (hz.trans hy.symm)

/-- If every overlap edge has a distinct two-edge chart detour, deleting any
    one undirected overlap edge preserves every existing chart route. -/
theorem single_failure_resilience {C : Type u} {P : Type v}
    (A : Atlas C P)
    (redundant : ∀ x y, Overlap A x y →
      ∃ z, z ≠ x ∧ z ≠ y ∧ Overlap A x z ∧ Overlap A z y)
    (a b : C) :
    ∀ {s t}, Route (Overlap A) s t → Route (Alive A a b) s t := by
  intro s t path
  induction path with
  | refl x =>
      exact Route.refl x
  | @cons x y z hxy rest ih =>
      by_cases failed : Broken a b x y
      · obtain ⟨mid, hmidX, hmidY, hxmid, hmidy⟩ := redundant x y hxy
        have safeFirst : ¬ Broken a b x mid := by
          intro h
          rcases broken_ends failed h with eq | eq
          · exact hmidX eq
          · exact hmidY eq
        have safeSecond : ¬ Broken a b mid y := by
          intro h
          rcases broken_ends (broken_flip failed) (broken_flip h) with eq | eq
          · exact hmidY eq
          · exact hmidX eq
        exact Route.cons ⟨hxmid, safeFirst⟩
          (Route.cons ⟨hmidy, safeSecond⟩ ih)
      · exact Route.cons ⟨hxy, failed⟩ ih

end AtlasResilience