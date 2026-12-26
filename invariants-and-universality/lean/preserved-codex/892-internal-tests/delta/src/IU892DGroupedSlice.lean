import IU892DGroupedPairs

/-! Restriction to an infinite group of budgets preserves all internal
levels and positions, including repeated entries. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

open FirstOrder Language
namespace IU.SmallTests.Grouped
open Paste
universe u v
variable {M : Type u} [L.Structure M] {α : Type v}
variable {w c J F A B s t U H d f i j k n m a b x y z u E l r p q P G R S J' W K g h v C T D' : M}

def Slice (R A J i w : M) : Prop :=
  Graph R w ∧ ∀ j k f, PairAt J j i k → Get A j f → Get R k f

theorem sliceD (R A J i w : α) :
    D fun e : α → M => Slice (e R) (e A) (e J) (e i) (e w) := by
  unfold Slice
  apply D.conj; apply D.Graph; apply D.all; apply D.all; apply D.all
  apply D.imp; apply dPairAt; apply D.imp; apply D.Get; apply D.Get

theorem slice (Z : ZF M) (hJ : ListsPairs J w) (inj : InjectiveOn J)
    (hA : BankAt A w) (hi : i ∈ₘ w) : ∃ R, Slice R A J i w := by
  obtain ⟨R,hR,h⟩ := build Z w (fun e => ∃ j, PairAt (e (par J)) j (e (par i)) (e fstV) ∧
    Get (e (par A)) j (e sndV)) (by apply D.ex; apply D.conj; apply dPairAt; apply D.Get)
    (by
      intro k hk
      obtain ⟨j,hj⟩ := hJ.hit Z hi hk
      obtain ⟨_,hp,_⟩ := id hj
      obtain ⟨f,hf⟩ := hA.1.2.1 j (hJ.1.domain hp)
      refine ⟨f,⟨j,hj,hf⟩,?_⟩
      rintro g ⟨j',hj',hg⟩
      have e := index_unique Z inj hj' hj
      subst j'
      exact hA.1.2.2 _ _ _ hg hf)
  change ∀ k f, Get R k f → ∃ j, PairAt J j i k ∧ Get A j f at h
  refine ⟨R,hR,fun j k f hj hf => ?_⟩
  obtain ⟨p,hp,he⟩ := id hj
  obtain ⟨a,b,_,hb,he'⟩ := (hJ.2 p).mp ⟨j,hp⟩
  obtain ⟨rfl,rfl⟩ := he.inj he'
  obtain ⟨g,hg⟩ := hR.2.1 k hb
  obtain ⟨j',hj',hg'⟩ := h _ _ hg
  have e := index_unique Z inj hj' hj
  subst j'
  exact hA.1.2.2 _ _ _ hg' hf ▸ hg

theorem Slice.from_global (hR : Slice R A J i w) (hA : BankAt A w) (hJ : ListsPairs J w)
    (hj : PairAt J j i k) (hf : Get R k f) : Get A j f := by
  obtain ⟨_,hp,_⟩ := id hj
  obtain ⟨g,hg⟩ := hA.1.2.1 j (hJ.1.domain hp)
  exact hR.1.2.2 _ _ _ (hR.2 j k g hj hg) hf ▸ hg

theorem Slice.unique (Z : ZF M) (hJ : ListsPairs J w) (hA : BankAt A w) (hi : i ∈ₘ w)
    (hR : Slice R A J i w) (hS : Slice S A J i w) : R = S := by
  apply Z.mapExt hR.1 hS.1
  intro k hk f g hf hg
  obtain ⟨j,hj⟩ := hJ.hit Z hi hk
  exact hA.1.2.2 _ _ _ (hR.from_global hA hJ hj hf) (hS.from_global hA hJ hj hg)

theorem Slice.bank (Z : ZF M) (hJ : ListsPairs J w) (hA : BankAt A w) (hi : i ∈ₘ w)
    (hR : Slice R A J i w) : BankAt R w := by
  refine ⟨hR.1,?_,?_⟩
  · intro k f hf
    obtain ⟨j,hj⟩ := hJ.hit Z hi (hR.1.domain hf)
    exact hA.2.1 _ _ (hR.from_global hA hJ hj hf)
  · rintro k l s ⟨f,hf,hs⟩
    obtain ⟨j,hj⟩ := hJ.hit Z hi (hR.1.domain hf)
    exact hA.2.2 j l s ⟨f,hR.from_global hA hJ hj hf,hs⟩

theorem Slice.limiting (Z : ZF M) (hw : Omega w) (hJ : ListsPairs J w)
    (hA : BankAt A w) (hi : i ∈ₘ w) (hR : Slice R A J i w)
    (hm : m ∈ₘ w) (hl : Limiting P m A c w) : Limiting P m R c w := by
  obtain ⟨a,ha,h⟩ := hl
  obtain ⟨H,hH⟩ := Z.maps m c
  obtain ⟨b,hb⟩ := Z.cut H (fun e => LimitAt (e (param R)) (e arg) (e (param w)))
    (by apply D.LimitAt)
  change ∀ x, x ∈ₘ b ↔ x ∈ₘ H ∧ LimitAt R x w at hb
  refine ⟨b,large_mono Z hw hm ha ?_,fun x hx =>
    (hb x).trans ⟨And.right,fun e => ⟨(hH x).mpr hx,e⟩⟩⟩
  intro x hx hxa
  refine (hb x).mpr ⟨(hH x).mpr hx,((h x hx).mp hxa).of_group_positions Z hw ?_⟩
  intro k hk
  obtain ⟨j,hj⟩ := hJ.hit Z hi hk
  obtain ⟨_,hp,_⟩ := id hj
  refine ⟨j,hJ.1.domain hp,fun l s hs => ?_⟩
  obtain ⟨d,hd,_,gs⟩ := hA.2.2 j l s hs
  obtain ⟨f,hf,hfs⟩ := hs
  exact ⟨s,d,⟨f,hR.2 _ _ _ hj hf,hfs⟩,hd,gs,gs,fun _ E he ht => ⟨E,he,ht⟩⟩

#check Slice.limiting
#print axioms sliceD
#print axioms slice
#print axioms Slice.from_global
#print axioms Slice.unique
#print axioms Slice.bank
#print axioms Slice.limiting
end IU.SmallTests.Grouped
