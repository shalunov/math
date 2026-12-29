import RR.ModelClosure
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ} {x y z r W : Real M} {i j k n m s e : N M}

namespace Listing
open Computes IU8114.Finite
variable {a b c d f : Fn M}

variable {P Q : N M → Real M → Prop}

variable {F : N M → N M → Real M → Prop}

theorem Test.sectionD (p : Test (fun i => F (lo i) (hi i)))
    (k : N M) (x : Real M) : LocalPred M (fun j => F k j x) := by
  intro Γ A i t
  simpa only [lo_cp,hi_cp] using p.definition ((Num.const k).cp t) (RV.const x)

theorem tally_mono {U V : N M → Prop} (u : LocalPred M U) (v : LocalPred M V)
    (w : ∀ j, j < n → U j → V j) : tally U n ≤ tally V n :=
  (tally_card u _).subset (tally_card v _) (fun i d => ⟨w i d.2 d.1,d.2⟩)

/-- The vote can be enumerated using positive witnesses to enough
entries. There is no negative query about the other votes. -/
theorem Test.vote (p : Test (fun i => F (lo i) (hi i)))
    (u : Computes (Null M) a) (v : Computes (Null M) b) :
    Test (fun i x => b i ≤ tally (fun j => F i j x) (a i)) := by
  let G := fun i t x => b i ≤ tally (Mask t) (a i) ∧
    ∀ j, j < a i → Mask t j → F i j x
  have r : Test (fun z => G (lo z) (hi z)) := by
    apply Test.both
    · exact test_check (Check.le (v.ap ident.left)
        (tallyPC (T:=fun q => Mask (hi q)) (maskPC ident.left.right ident.right) (u.ap ident.left)))
    apply Test.every (F:=fun q j x => Mask (hi q) j → F (lo q) j x) _ (u.ap ident.left)
    apply Test.unless (maskPC ident.left.right ident.right)
    apply (p.pre (ident.left.left.pair ident.right)).congr
    intro i x
    simp only [lo_cp,hi_cp]
  apply (Test.ex (F:=G) r).congr
  intro i x
  have t : LocalPred M (fun j => F i j x) := Test.sectionD (F:=F) p i x
  constructor
  · rintro ⟨w,d,h⟩
    exact ll d (tally_mono (fun j => maskD (Num.const _) j) t h)
  intro h
  obtain ⟨w,d⟩ := mask_of_pred (P:=fun j => F i j x ∧ j < a i)
    (fun j => (t j).and (j.lt (Num.const _))) ⟨a i,fun _ e => e.2⟩
  exact ⟨w,ll h (tally_mono t (fun j => maskD (Num.const w) j)
    (fun j l k => (d _).mpr ⟨k,l⟩)),fun j _ v => ((d _).mp v).1⟩

def InMask (t : N M) (x : Real M) := ∀ i, Mask t i → bit x i = 1

theorem finite_show (h : Shows s x) : ∃ t, InMask t x ∧ Shows s (record t) := by
  have f : Inside (look s) := graph_exists ((Num.const s).look (Num.norm (V.root M)))
  obtain ⟨n,l⟩ := finite_bound f (lo s)
  obtain ⟨t,w⟩ := mask_of_pred (P:=fun j => j ≤ n ∧ bit x j = 1)
    (fun j => (j.le (Num.const n)).and ((bitD (RV.const _) j).eq (Num.const _)))
    ⟨S n,fun _ e => ltS.mpr e.1⟩
  exact ⟨t,fun i v => ((w _).mp v).2,fun i u =>
    (record_spec _ _).mpr ((w _).mpr ⟨l i u,h i u⟩)⟩

theorem finite_run (p : Op M) (i : N M) (x : Real M) :
    bit (run p x) i = 1 ↔ ∃ t, bit (run p (record t)) i = 1 ∧ InMask t x := by
  constructor
  · intro e
    obtain ⟨v,u,h⟩ := (run_spec _ _ _).mp e
    obtain ⟨t,r,l⟩ := finite_show h
    exact ⟨t,(run_spec _ _ _).mpr ⟨v,u,l⟩,r⟩
  rintro ⟨t,e,h⟩
  exact mono p (fun j u => h j ((record_spec _ _).mp u)) e

end Listing
end RR.Internal
