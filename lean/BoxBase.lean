import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

/-! Windows, orientations, and parity tests. The bit true denotes an odd label in
the original strip. For a reflected coordinate the preferred bit is reversed. -/
open Finset
namespace GoodBox

abbrev Word (k : ℕ) := Fin k → Bool
abbrev Off (k : ℕ) := Fin k → ℕ
def Valid (m t : ℕ) : Prop := 1 ≤ t ∧ t ≤ m
def Near (x y : ℕ) : Prop := x + 1 = y ∨ y + 1 = x
def buffer (k : ℕ) : ℕ := 2 * 2^k + 1

structure Frame (k m : ℕ) where
  side : Word k → Bool
  aim : Word k
  z : ℕ → Word k → Fin k → ℕ
  apart : ∀ t, Valid m t → ∀ p q, p ≠ q →
    ∃ i, p i ≠ q i ∧ Near (z t p i) (z t q i)
  stay : ∀ t, Valid m t → Valid m (t+1) →
    ∃ b, ∀ p, side p = b → z t p = z (t+1) p

variable {k m : ℕ}

def CleanAt (F : Frame k m) (t : ℕ) (i : Fin k) (r : ℕ) : Prop :=
  ∀ p, F.z t p i ≠ t + r

def Clean (F : Frame k m) (t : ℕ) (r : Off k) : Prop :=
  ∀ i, CleanAt F t i (r i)

def Accept (F : Frame k m) (S : Finset (Fin k)) (a : Word k)
    (t : ℕ) (r : Off k) (p : Word k) (i : Fin k) : Prop :=
  if i ∈ S then (p i = F.aim i ↔ t + r i < F.z t p i) else p i = a i

def Wins (F : Frame k m) (S : Finset (Fin k)) (a : Word k)
    (t : ℕ) (r : Off k) (p : Word k) : Prop :=
  ∀ i, Accept F S a t r p i

theorem card_word (k : ℕ) : Fintype.card (Word k) = 2^k := by
  simp [Word]

theorem clean_offset (F : Frame k m) (t v : ℕ) (i : Fin k) (l : ℕ) :
    ∃ r, l ≤ r ∧ r < l + buffer k ∧ CleanAt F t i r ∧ CleanAt F v i r := by
  let bad (u : ℕ) := (univ : Finset (Word k)).image (fun p ↦ F.z u p i - u)
  have hbad (u : ℕ) : (bad u).card ≤ 2^k :=
    (card_image_le).trans (by rw [card_univ, card_word])
  have hb := (card_union_le (bad t) (bad v)).trans (Nat.add_le_add (hbad t) (hbad v))
  have hs : ¬ Ico l (l + buffer k) ⊆ bad t ∪ bad v := by
    intro h
    have hh := card_le_card h
    rw [Nat.card_Ico] at hh
    unfold buffer at hh
    omega
  obtain ⟨r, hr, h⟩ := not_subset.mp hs
  obtain ⟨h1, h2⟩ := mem_Ico.mp hr
  refine ⟨r,h1,h2,?_,?_⟩
  · intro p he
    exact h (mem_union_left _ (mem_image.mpr ⟨p,mem_univ _,by omega⟩))
  · intro p he
    exact h (mem_union_right _ (mem_image.mpr ⟨p,mem_univ _,by omega⟩))

theorem clean_pair (F : Frame k m) (t v l : ℕ) :
    ∃ r, (∀ i, l ≤ r i ∧ r i < l + buffer k) ∧ Clean F t r ∧ Clean F v r := by
  have h := fun i ↦ clean_offset F t v i l
  let r : Off k := fun i ↦ (h i).choose
  exact ⟨r, fun i ↦ ⟨(h i).choose_spec.1,(h i).choose_spec.2.1⟩,
    fun i ↦ (h i).choose_spec.2.2.1, fun i ↦ (h i).choose_spec.2.2.2⟩

theorem opposite (F : Frame k m) (S : Finset (Fin k)) (a : Word k)
    {t : ℕ} {r : Off k} (hr : Clean F t r) (p q : Word k) (i : Fin k)
    (hb : p i ≠ q i) (hn : Near (F.z t p i) (F.z t q i)) :
    Accept F S a t r p i ↔ ¬ Accept F S a t r q i := by
  have h1 := hr i p
  have h2 := hr i q
  unfold Near at hn
  have hs : t + r i < F.z t p i ↔ t + r i < F.z t q i := by omega
  have hd (b : Bool) : p i = b ↔ q i ≠ b := by
    revert hb
    cases p i <;> cases q i <;> cases b <;> decide
  unfold Accept
  split
  · rw [hs, hd]; tauto
  · exact hd _

theorem unique_winner (F : Frame k m) (S : Finset (Fin k)) (a : Word k)
    {t : ℕ} (ht : Valid m t) {r : Off k} (hr : Clean F t r) :
    ∃! p, Wins F S a t r p := by
  classical
  let f : Word k → Word k := fun p i ↦ decide (Accept F S a t r p i)
  have hinj : Function.Injective f := by
    intro p q he
    by_contra hn
    obtain ⟨i,hb,hd⟩ := F.apart t ht p q hn
    have h := congrFun he i
    simp only [f, decide_eq_decide] at h
    have := opposite F S a hr p q i hb hd
    tauto
  obtain ⟨p,hp⟩ := (Finite.injective_iff_surjective.mp hinj) (fun _ ↦ true)
  have alltrue (q : Word k) : (f q = fun _ ↦ true) ↔ Wins F S a t r q := by
    simp [funext_iff, f, Wins]
  refine ⟨p,(alltrue p).mp hp,?_⟩
  intro q hq
  exact hinj (((alltrue q).mpr hq).trans hp.symm)

end GoodBox
