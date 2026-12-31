import BoxSwitch

/-! With stable proper restrictions there is a unique coordinate of change. -/
open Finset
namespace GoodBox

variable {k m : ℕ} {F : Frame k m} {B : Panel} {S : Finset (Fin k)}
  {a p q : Word k} {t v : ℕ} {r u : Off k}

theorem forced_pair (h : Rigid F B S) {i j : Fin k}
    (d : Switch F B S a t p q i) (hj : j ∈ S) (hne : i ≠ j) :
    ∃ u w, Hit F B ((S.erase j).erase i)
      (Function.update (Function.update a j (p j)) i (q i)) t u w ∧
        F.side w = F.side p := by
  obtain ⟨hi,hd,r,u,x,y,hs⟩ := d
  let c := Function.update a j (p j)
  have x' : Hit F B (S.erase j) c t r p := erase_hits x j
  obtain ⟨w, hw, _⟩ := unique_winner F (S.erase j) c x.valid y.clean
  have z : Hit F B (S.erase j) c t u w := ⟨y.time,y.valid,y.bounds,y.clean,hw⟩
  have hp : F.side w = F.side p := by
    by_contra he
    exact h _ (erase_ssubset hj) c ⟨t,u,w,t,r,p,z,x',he⟩
  have ne : p ≠ w := by
    intro he
    subst w
    have hg : Hit F B S a t u p := by
      refine ⟨y.time,y.valid,y.bounds,y.clean,?_⟩
      intro l
      by_cases hl : l = j
      · subst l
        simpa [Accept, hs j hne.symm] using x.win j
      · simpa [Accept,hl,c] using z.win l
    exact hd (congrArg F.side (winners_same hg y))
  have hwq : w i = q i := by
    have hw' := gained x' z (mem_erase.mpr ⟨hne,hi⟩) hs ne
    have hq' := gained x y hi hs (fun he ↦ hd (congrArg F.side he))
    by_cases hc : u i < r i
    · exact (hw'.mpr hc).trans (hq'.mpr hc).symm
    · exact bit_complement (mt hw'.mp hc) (mt hq'.mp hc)
  have hw'' := erase_hits z i
  rw [hwq] at hw''
  exact ⟨u,w,hw'',hp⟩

theorem single_switch (h : Rigid F B S) {i j : Fin k}
    (d : Switch F B S a t p q i) (e : Switch F B S a v p q j) : i = j := by
  by_contra hne
  obtain ⟨w,x,hx,hxp⟩ := forced_pair h d e.1 hne
  obtain ⟨u,y,hy,hyq⟩ := forced_pair h (reverse_switch e) d.1 (Ne.symm hne)
  have he : (S.erase i).erase j = (S.erase j).erase i := by
    ext l; simp only [mem_erase]; tauto
  rw [he, Function.update_comm hne] at hy
  have hsub : (S.erase j).erase i ⊂ S := by
    have hi : i ∈ S := d.1
    have hj : j ∈ S := e.1
    grind
  exact h _ hsub _ ⟨t,w,x,v,u,y,hx,hy,by rw [hxp,hyq]; exact d.2.1⟩

theorem choose_order (h : Rigid F B S)
    (x : Hit F B S a t r p) (y : Hit F B S a v u q) (hd : F.side p ≠ F.side q)
    {l : ℕ} (fl : Flex F B S a l) :
    ∃ r' u', Hit F B S a l r' p ∧ Hit F B S a l u' q := by
  have hm : Mixed F B S a := ⟨t,r,p,v,u,q,x,y,hd⟩
  obtain ⟨r',w,u',z,hw,hz,he⟩ := fl
  by_cases hei : F.side w = F.side p
  · have hej := bit_complement (x := F.side z) (y := F.side q)
      (hei ▸ he.symm) hd.symm
    have h1 := patterns_same h hm hw x hei
    have h2 := patterns_same h hm hz y hej
    subst w; subst z
    exact ⟨r',u',hw,hz⟩
  · have hej : F.side w = F.side q := bit_complement hei hd.symm
    have hez : F.side z = F.side p := bit_complement he.symm (Ne.symm hei)
    have h1 := patterns_same h hm hw y hej
    have h2 := patterns_same h hm hz x hez
    subst w; subst z
    exact ⟨u',r',hz,hw⟩

end GoodBox
