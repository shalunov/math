import B2MoveHeight
import SharpActualRankRootCode
import SharpActualRankConstructibleLimit
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}

open IU13B1.Large IU16410.ZFCModel.Bank13B2
variable {W : ZFCModel.{0}} {κ H : W.obj}
variable (h : Inaccessible W κ) (v : levels W κ H)
local notation "U" => rankModel h v

theorem cutoff_within (Par : (U).obj) (L : W.obj)
    (l : relativeLast W (sharpMarkedDefBase W Par.val) κ L) :
    W.sub L (W.app H κ) := by
  obtain ⟨J,j,t⟩ := l
  have keep := j
  obtain ⟨_,_,_,_,rows⟩ := j
  have lim : ¬∃ i, W.mem i κ ∧ κ = W.succ i := by
    rintro ⟨i,m,e⟩
    have q := inaccessible_succ_mem h m
    rw [← e] at q
    exact not_self q
  intro x m
  obtain ⟨a,Y,b,d,u⟩ := ((rows _ _ t).2 lim _).mp m
  let a' : (U).obj := ⟨a,v.ordinals h.1.1 (at_top _ _) _ b⟩
  have o := ord_mem h.1.1 b
  obtain ⟨Z,⟨F,f,r⟩⟩ := sharp_marked_stage_exists U Par a' ((RankSets.ordinal_iff h v a').mpr o)
  have eq := sharp_marked_histories_overlap o h.1.1
    (sharp_actual_rank_marked_history h v Par a' F f) keep _ _ _ r d
  exact sharp_actual_rank_member h v Z (eq.symm ▸ u)

theorem cutoff_truth (Par : (U).obj) (L : W.obj)
    (l : relativeLast W (sharpMarkedDefBase W Par.val) κ L) (s : Nat → (U).obj) (φ : Formula) :
    sharpSat U Par s φ ↔
      sharpClassSat W.mem (fun z => W.mem z L) (fun i => (s i).val) φ := by
  unfold sharpSat
  induction φ generalizing s with
  | eq i j => exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
  | mem _ _ | bot => rfl
  | imp _ _ ih jh => exact imp_congr (ih _) (jh _)
  | all φ ih =>
    have eq (x : (U).obj) :
        (fun i => (push x s i).val) = push x.val (fun i => (s i).val) := by
      funext i; cases i <;> rfl
    have step (x : (U).obj) := ih (push x s)
    simp only [eq] at step
    constructor
    · intro w x m
      let x' : (U).obj := ⟨x,cutoff_within h v Par L l _ m⟩
      exact (step x').mp (w x' ((sharp_actual_rank_constructible_is_ambient_limit h v Par x' L l).mpr m))
    intro w x m
    exact (step x).mpr (w x.val ((sharp_actual_rank_constructible_is_ambient_limit h v Par x L l).mp m))

end IU13B2.Dyadic.InternalTree.Loom
