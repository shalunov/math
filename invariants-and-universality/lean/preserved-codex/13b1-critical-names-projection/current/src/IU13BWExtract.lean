import IU13BWTag
import IU13BEmbLogic

/-! Transfer the coding formula on the entire target set. The target
argument need not be an image under the embedding. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
universe u
variable {M : ZFCModel.{u}} {δ θ H V A B C X N j κ l β x y z : M.obj}

theorem single_in (t : M.isTrans X) (m : M.mem y X) (n : M.mem x X)
    (p : ∀ z, M.mem z X → (M.mem z y ↔ z = x)) :
    y = M.singleton x := by
  apply M.laws.ext
  intro z
  rw [one_value]
  exact ⟨fun h => (p z (t y m z h)).mp h, fun e => (p z (e.symm ▸ n)).mpr e⟩

theorem Elementary.read_tag (e : Elementary M X N j) (tx : M.isTrans X) (tn : M.isTrans N)
    (a : M.mem A X) (b : M.mem B X) (enc : ∀ u, M.mem (tag M u) B ↔ M.mem u A)
    (m : M.mem (tag M x) N) :
    M.mem (tag M x) (M.app j B) ↔ M.mem x (M.app j A) := by
  have s := ((Emb.member M 5 3).iff (Emb.equal M 5 2)).all 5
  have t := ((Emb.member M 5 4).iff (Emb.equal M 5 3)).all 5
  have f := e.transfer3 ((((s.and t).imp
    ((Emb.member M 4 1).iff (Emb.member M 2 0))).all 4 |>.all 3) |>.all 2) a b a
  change (∀ u, M.mem u X → ∀ v, M.mem v X → ∀ w, M.mem w X →
    ((∀ z, M.mem z X → (M.mem z v ↔ z = u)) ∧ (∀ z, M.mem z X → (M.mem z w ↔ z = v))) →
    (M.mem w B ↔ M.mem u A)) ↔
    (∀ u, M.mem u N → ∀ v, M.mem v N → ∀ w, M.mem w N →
    ((∀ z, M.mem z N → (M.mem z v ↔ z = u)) ∧ (∀ z, M.mem z N → (M.mem z w ↔ z = v))) →
    (M.mem w (M.app j B) ↔ M.mem u (M.app j A))) at f
  have n := tn _ m (M.singleton x) ((one_value M _ _).mpr rfl)
  have k := tn _ n x ((one_value M _ _).mpr rfl)
  refine f.mp ?_ _ k _ n _ m ⟨fun _ _ => one_value M _ _,fun _ _ => one_value M _ _⟩
  intro u hu v hv w hw p
  rw [single_in tx hw hv p.2,single_in tx hv hu p.1]
  exact enc u

theorem Elementary.reflect_between (e : Elementary M X N j)
    (a : M.mem x X) (b : M.mem B X) (k : M.mem κ X)
    (fix : M.app j x = x) (ny : M.mem y N)
    (l : M.mem x y) (r : M.mem y (M.app j κ)) (p : M.mem y (M.app j B)) :
    ∃ z, M.mem z B ∧ M.mem z κ ∧ M.mem x z := by
  have test := e.transfer3 (((Emb.member M 3 1).and
    ((Emb.member M 3 2).and (Emb.member M 0 3))).some 3) a b k
  change (∃ z, M.mem z X ∧ M.mem z B ∧ M.mem z κ ∧ M.mem x z) ↔
    (∃ z, M.mem z N ∧ M.mem z (M.app j B) ∧ M.mem z (M.app j κ) ∧ M.mem (M.app j x) z) at test
  rw [fix] at test
  obtain ⟨z,_,u⟩ := test.mpr ⟨y,ny,p,r,l⟩
  exact ⟨z,u⟩

theorem Elementary.map_trans (e : Elementary M X N j) (tn : M.isTrans N)
    (a : M.mem x X) (tx : M.isTrans x) : M.isTrans (M.app j x) := by
  have t := e.transfer3 ((((Emb.member M 1 0).and (Emb.member M 2 1)).imp
    (Emb.member M 2 0)).all 2 |>.all 1) a a a
  have f : ∀ v, M.mem v N → ∀ w, M.mem w N →
      M.mem v (M.app j x) ∧ M.mem w v → M.mem w (M.app j x) :=
    t.mp (fun v _ w _ p => tx v p.1 w p.2)
  intro v h w u
  have m := tn _ (e.1.2 _ a).1 _ h
  exact f _ m _ (tn _ m _ u) ⟨h,u⟩

end IU13B1.Large
