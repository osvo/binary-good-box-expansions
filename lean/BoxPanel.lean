import BoxBase

/-! Time and offset intervals. We require regular offsets also at fixed bits,
so that the same samples are available to every restriction. -/
open Finset
namespace GoodBox

structure Panel where
  first : ℕ
  last : ℕ
  lo : ℕ
  hi : ℕ

def Time (B : Panel) (t : ℕ) : Prop := B.first ≤ t ∧ t ≤ B.last
def Span (B : Panel) (k m : ℕ) : Prop :=
  1 ≤ B.first ∧ B.first ≤ B.last ∧ B.last ≤ m ∧ B.lo + buffer k ≤ B.hi

def Inside (B : Panel) {k : ℕ} (r : Off k) : Prop :=
  ∀ i, B.lo ≤ r i ∧ r i ≤ B.hi
def Inner (B : Panel) {k : ℕ} (r : Off k) : Prop :=
  ∀ i, B.lo + buffer k ≤ r i ∧ r i + buffer k ≤ B.hi

structure Hit {k m : ℕ} (F : Frame k m) (B : Panel) (S : Finset (Fin k))
    (a : Word k) (t : ℕ) (r : Off k) (p : Word k) : Prop where
  time : Time B t
  valid : Valid m t
  bounds : Inside B r
  clean : Clean F t r
  win : Wins F S a t r p

def Mixed {k m : ℕ} (F : Frame k m) (B : Panel) (S : Finset (Fin k)) (a : Word k) : Prop :=
  ∃ t r p v u q, Hit F B S a t r p ∧ Hit F B S a v u q ∧ F.side p ≠ F.side q

def Rigid {k m : ℕ} (F : Frame k m) (B : Panel) (S : Finset (Fin k)) : Prop :=
  ∀ T : Finset (Fin k), T ⊂ S → ∀ c, ¬ Mixed F B T c

def Flex {k m : ℕ} (F : Frame k m) (B : Panel) (S : Finset (Fin k)) (a : Word k)
    (t : ℕ) : Prop :=
  ∃ r p u q, Hit F B S a t r p ∧ Hit F B S a t u q ∧ F.side p ≠ F.side q

variable {k m : ℕ} {F : Frame k m} {B : Panel} {S : Finset (Fin k)}
  {a p q : Word k} {t v : ℕ} {r u : Off k}

theorem span_valid (h : Span B k m) (ht : Time B t) : Valid m t :=
  ⟨le_trans h.1 ht.1,le_trans ht.2 h.2.2.1⟩

theorem erase_hits (x : Hit F B S a t r p) (i : Fin k) :
    Hit F B (S.erase i) (Function.update a i (p i)) t r p := by
  refine ⟨x.time,x.valid,x.bounds,x.clean,?_⟩
  intro j
  by_cases hj : j = i
  · subst j
    simp [Accept]
  · simpa [Accept, hj, Function.update_of_ne hj] using x.win j

theorem fixed_bit (x : Hit F B S a t r p) {i : Fin k} (hi : i ∉ S) :
    p i = a i := by simpa [Accept, hi] using x.win i

theorem moving_bit (x : Hit F B S a t r p) {i : Fin k} (hi : i ∈ S) :
    p i = F.aim i ↔ t + r i < F.z t p i := by simpa [Accept, hi] using x.win i

theorem patterns_differ (h : Rigid F B S) (x : Hit F B S a t r p)
    (y : Hit F B S a v u q) (hd : F.side p ≠ F.side q) {i : Fin k} (hi : i ∈ S) :
    p i ≠ q i := by
  intro he
  have hx := erase_hits x i
  have hy := erase_hits y i
  rw [← he] at hy
  exact h _ (erase_ssubset hi) _ ⟨t,r,p,v,u,q,hx,hy,hd⟩

theorem bit_complement {x y z : Bool} (h : x ≠ z) (g : y ≠ z) : x = y := by
  revert h g; cases x <;> cases y <;> cases z <;> decide

theorem patterns_same (h : Rigid F B S) (mx : Mixed F B S a)
    (x : Hit F B S a t r p) (y : Hit F B S a v u q) (he : F.side p = F.side q) :
    p = q := by
  obtain ⟨t₁,r₁,p₁,t₂,r₂,p₂,x₁,x₂,hd⟩ := mx
  funext i
  by_cases hi : i ∈ S
  · by_cases hh : F.side p = F.side p₁
    · have hp : F.side p ≠ F.side p₂ := hh ▸ hd
      exact bit_complement (patterns_differ h x x₂ hp hi)
        (patterns_differ h y x₂ (he ▸ hp) hi)
    · exact bit_complement (patterns_differ h x x₁ hh hi)
        (patterns_differ h y x₁ (he ▸ hh) hi)
  · exact (fixed_bit x hi).trans (fixed_bit y hi).symm

theorem winners_same (x : Hit F B S a t r p) (y : Hit F B S a t r q) : p = q :=
  (unique_winner F S a x.valid x.clean).unique x.win y.win

theorem transport (x : Hit F B S a t r p) (y : Hit F B S a (t+1) r q) :
    F.side p = F.side q := by
  obtain ⟨b, hb⟩ := F.stay t x.valid y.valid
  have ht (w : Word k) (hw : F.side w = b) :
      Wins F S a t r w ↔ Wins F S a (t+1) r w := by
    apply forall_congr'
    intro i
    have hz := hb w hw
    have hc := y.clean i w
    have hh : t + r i < F.z t w i ↔ t + 1 + r i < F.z (t+1) w i := by
      rw [hz]
      omega
    simp only [Accept, hh]
  by_cases hp : F.side p = b
  · have hq := (unique_winner F S a y.valid y.clean).unique ((ht p hp).mp x.win) y.win
    rw [hq]
  by_cases hq : F.side q = b
  · have he := (unique_winner F S a x.valid x.clean).unique x.win ((ht q hq).mpr y.win)
    rw [he]
  exact bit_complement hp hq

theorem common_hits (F : Frame k m) (S : Finset (Fin k)) (a : Word k)
    (hs : Span B k m) (ht : Time B t) (hv : Time B v)
    (l : ℕ) (hl : B.lo ≤ l) (hu : l + buffer k ≤ B.hi + 1) :
    ∃ r p q, Hit F B S a t r p ∧ Hit F B S a v r q ∧
      ∀ i, l ≤ r i ∧ r i < l + buffer k := by
  obtain ⟨r, h, h₁, h₂⟩ := clean_pair F t v l
  have hr : Inside B r := fun i ↦ by have := h i; omega
  obtain ⟨p, hp, _⟩ := unique_winner F S a (span_valid hs ht) h₁
  obtain ⟨q, hq, _⟩ := unique_winner F S a (span_valid hs hv) h₂
  exact ⟨r,p,q,⟨ht,span_valid hs ht,hr,h₁,hp⟩,⟨hv,span_valid hs hv,hr,h₂,hq⟩,h⟩

end GoodBox
