import BoxCount

/-! Read a strip from one end. The depth of an odd label is the label itself.
For an even label take its reflection in the centre of its coordinate path. -/
open Finset
namespace GoodBox

structure Front (k m : ℕ) (a : Off k) where
  side : Word k → Bool
  d : ℕ → Word k → Off k
  start : ∀ p, side p = true → ∃ i, d 1 p i = 1
  range : ∀ t, Valid m t → ∀ p i, 1 ≤ d t p i ∧ d t p i ≤ 2*a i
  serve : ∀ t, Valid m t → ∀ p q, p ≠ q →
    ∃ i, p i ≠ q i ∧ (d t p i + d t q i = 2*a i ∨ d t p i + d t q i = 2*a i+2)
  stay : ∀ t, Valid m t → Valid m (t+1) →
    ∃ b, ∀ p, side p = b → d t p = d (t+1) p

variable {k m : ℕ} {a : Off k} {t l v : ℕ} {r : Off k} {w p : Word k}

def face (D : Front k m a) (w : Word k) : Frame k m where
  side := D.side
  aim := w
  z := fun t p i ↦ if p i = w i then D.d t p i else 2*a i+1 - D.d t p i
  apart := by
    intro t ht p q hpq
    obtain ⟨i,hb,hd⟩ := D.serve t ht p q hpq
    have h₁ := D.range t ht p i
    have h₂ := D.range t ht q i
    refine ⟨i,hb,?_⟩
    have he : p i = w i ↔ q i ≠ w i := by
      constructor
      · intro e; exact e ▸ hb.symm
      · intro h; exact bit_complement hb (Ne.symm h)
    unfold Near
    by_cases eq : q i = w i
    · rw [if_neg (mt he.mp (not_not.mpr eq)),if_pos eq]; omega
    · rw [if_pos (he.mpr eq),if_neg eq]; omega
  stay := by
    intro t ht ht'
    obtain ⟨b,h⟩ := D.stay t ht ht'
    refine ⟨b,?_⟩
    intro p hp
    simp only [h p hp]

def Deep (D : Front k m a) (t l : ℕ) : Prop :=
  ∃ p, D.side p = true ∧ ∀ i, t + l < D.d t p i

def fixed (k : ℕ) : Word k := fun _ ↦ false

theorem depth_winner (D : Front k m a)
    (h : Wins (face D w) univ (fixed k) t r p)
    (hc : Clean (face D w) t r) (ha : ∀ i, t + r i ≤ a i) :
    ∀ i, t + r i < D.d t p i := by
  intro i
  have hw := h i
  have he := hc i p
  have hu := ha i
  by_cases hp : p i = w i
  · simpa [Accept,face,hp] using hw
  · simp [Accept,face,hp] at hw he
    omega

theorem depth_forces (D : Front k m a) (h : ∀ i, t + l < D.d t p i)
    (hu : ∀ i, r i ≤ l) : Wins (face D p) univ (fixed k) t r p := by
  intro i
  simp [Accept,face]
  exact lt_of_le_of_lt (Nat.add_le_add_left (hu i) t) (h i)

theorem depth_start (D : Front k m a) (l : ℕ) : ¬ Deep D 1 l := by
  rintro ⟨p,hp,h⟩
  obtain ⟨i,hi⟩ := D.start p hp
  have := h i
  omega

theorem depth_middle (D : Front k m a) (hm : 1 ≤ m)
    (ha : ∀ i, m + l + buffer k ≤ a i) :
    ∃ p, ∀ i, m + l < D.d m p i := by
  obtain ⟨u, hu, hc, _⟩ := clean_pair (face D (fixed k)) m m l
  obtain ⟨p, hp, _⟩ := unique_winner _ univ (fixed k) (show Valid m m from ⟨hm,le_rfl⟩) hc
  have hl : ∀ i, m + u i ≤ a i := by
    intro i; have := ha i; have := hu i; omega
  exact ⟨p, fun i ↦ lt_of_le_of_lt (Nat.add_le_add_left (hu i).1 m)
    (depth_winner D hp hc hl i)⟩

/-- Two consecutive windows cannot skip a full interval of offsets. -/
theorem depth_step (D : Front k m a) (ht : Valid m t) (hv : Valid m (t+1))
    (ha : ∀ i, m + l + buffer k ≤ a i)
    (h : Deep D (t+1) (l + buffer k)) : Deep D t l := by
  obtain ⟨p,hp,hd⟩ := h
  obtain ⟨u,hu,hc,hc'⟩ := clean_pair (face D p) t (t+1) l
  obtain ⟨q,hq,_⟩ := unique_winner _ univ (fixed k) ht hc
  let B : Panel := ⟨t,t+1,l,l+buffer k⟩
  have hb : Inside B u := fun i ↦ ⟨(hu i).1,(hu i).2.le⟩
  have x : Hit (face D p) B univ (fixed k) t u q :=
    ⟨⟨le_rfl,Nat.le_succ _⟩,ht,hb,hc,hq⟩
  have y : Hit (face D p) B univ (fixed k) (t+1) u p :=
    ⟨⟨Nat.le_succ _,le_rfl⟩,hv,hb,hc',depth_forces D hd (fun i ↦ (hu i).2.le)⟩
  have hl : ∀ i, t + u i ≤ a i := by
    intro i; have := ha i; have := hu i; have := ht.2; omega
  exact ⟨q,(transport x y).trans hp, fun i ↦
    lt_of_le_of_lt (Nat.add_le_add_left (hu i).1 t) (depth_winner D hq hc hl i)⟩

end GoodBox
