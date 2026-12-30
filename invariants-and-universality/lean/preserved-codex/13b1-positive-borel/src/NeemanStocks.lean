import NeemanFiniteRows
import RelayEmbeddingFunctionSpaceNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000

open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {X P j n W t θ H A B D R : M.obj}

/-- Powers and exponentials computed over the indicated structure. -/
def Powers (M : ZFCModel.{0}) (X : M.obj) :=
  ∀ a, M.mem a X → ∃ b, M.mem b X ∧ ∀ s, M.mem s X → (M.mem s b ↔ M.sub s a)
def Spaces (M : ZFCModel.{0}) (X : M.obj) :=
  ∀ d, M.mem d X → ∀ a, M.mem a X → ∃ b, M.mem b X ∧
    ∀ f, M.mem f X → (M.mem f b ↔ M.Map f d a)

private theorem powers_iff (tx : M.isTrans X) :
    Powers M X ↔ ∀ a, M.mem a X → ∃ b, M.mem b X ∧ ∀ s, M.mem s X →
      (M.mem s b ↔ ∀ i, M.mem i X → M.mem i s → M.mem i a) := by
  unfold Powers
  refine forall_congr' fun a => imp_congr_right fun _ => exists_congr fun b =>
    and_congr_right fun _ => forall_congr' fun s => imp_congr_right fun sx => ?_
  exact iff_congr Iff.rfl ⟨fun u i _ => u i,fun u i hi => u i (tx _ sx _ hi) hi⟩

private theorem spaces_iff (tx : M.isTrans X) :
    Spaces M X ↔ ∀ d, M.mem d X → ∀ a, M.mem a X → ∃ b, M.mem b X ∧
      ∀ f, M.mem f X → (M.mem f b ↔ MapInRank M X d a f) := by
  unfold Spaces
  refine forall_congr' fun d => imp_congr_right fun dx => forall_congr' fun a =>
    imp_congr_right fun ax => exists_congr fun _ => and_congr_right fun _ =>
      forall_congr' fun _ => imp_congr_right fun fx => ?_
  exact iff_congr Iff.rfl (mapInRank_iff tx dx ax fx).symm

theorem powers_transfer (e : Elementary M X P j) (tx : M.isTrans X) (tp : M.isTrans P)
    (d : M.mem t X) : Powers M X ↔ Powers M P := by
  rw [powers_iff tx,powers_iff tp]
  exact e.transfer3 ((((member M 2 1).iff (((member M 3 2).imp (member M 3 0)).all 3)
    |>.all 2).some 1).all 0) d d d

theorem spaces_transfer (e : Elementary M X P j) (tx : M.isTrans X) (tp : M.isTrans P)
    (d : M.mem t X) : Spaces M X ↔ Spaces M P := by
  rw [spaces_iff tx,spaces_iff tp]
  exact e.transfer3 (((((member M 3 2).iff (mapInRank_adm M)).all 3 |>.some 2).all 1).all 0) d d d

structure Stocks (M : ZFCModel.{0}) (X : M.obj) : Prop extends FiniteCore M X where
  powers : Powers M X
  spaces : Spaces M X

theorem rank_stocks (o : M.Ordinal θ) (lim : ∀ i, M.mem i θ → M.mem (M.succ i) θ)
    (h : levels M θ H) (w : M.mem M.omega (M.app H θ)) : Stocks M (M.app H θ) := by
  refine ⟨⟨h.trans o (at_top _ _),w,rank_adjoins o lim h⟩,?_,?_⟩
  · intro a ax
    obtain ⟨i,hi,s⟩ := (h.2 _ (at_top _ _) _).mp ax
    refine ⟨M.power a,(h.2 _ (at_top _ _) _).mpr ⟨_,lim _ hi,?_⟩,
      fun _ _ => M.laws.power_spec _ _⟩
    intro z hz
    exact (h.2 _ (below_top (lim _ hi)) _).mpr
      ⟨_,at_top _ _,fun _ k => s _ ((M.laws.power_spec _ _).mp hz _ k)⟩
  · intro d dx a ax
    obtain ⟨B,c⟩ := M.map_space d a
    exact ⟨B,Lift.rank_tuples o lim h dx ax c,fun f _ => c f⟩

namespace Stocks
variable (h : Stocks M X)
include h

theorem up (e : Elementary M X P j) (tp : M.isTrans P) : Stocks M P :=
  ⟨h.toFiniteCore.up e tp,(powers_transfer e h.trans tp h.nat).mp h.powers,
    (spaces_transfer e h.trans tp h.nat).mp h.spaces⟩

theorem down (e : Elementary M P X j) (tp : M.isTrans P) (op : M.mem M.omega P) :
    Stocks M P :=
  ⟨⟨tp,op,(adjoins_transfer e tp h.trans op).mpr h.add⟩,
    (powers_transfer e tp h.trans op).mpr h.powers,(spaces_transfer e tp h.trans op).mpr h.spaces⟩

theorem all_codes (nw : M.mem n M.omega) (wx : M.mem W X) :
    ∃ U, M.mem U X ∧ codes M n W U := by
  obtain ⟨U,u,r⟩ := h.spaces _ (h.trans _ h.nat _ nw) _ wx
  exact ⟨U,u,fun t => ⟨fun m => (r _ (h.trans _ u _ m)).mp m,
    fun m => (r _ (h.words (h.trans _ wx) nw m)).mpr m⟩⟩

theorem codes_mem (nw : M.mem n M.omega) (wx : M.mem W X) (c : codes M n W A) :
    M.mem A X := by
  obtain ⟨U,u,r⟩ := h.all_codes nw wx
  have eq : U = A := M.laws.ext _ _ (fun t => (r t).trans (c t).symm)
  exact eq ▸ u

theorem code_power (nw : M.mem n M.omega) (wx : M.mem W X) (c : codes M n W A) :
    ∃ U, M.mem U X ∧ ∀ s, M.mem s U ↔ M.mem s X ∧ M.sub s A := by
  obtain ⟨U,u,r⟩ := h.powers _ (h.codes_mem nw wx c)
  exact ⟨U,u,fun s => ⟨fun m => ⟨h.trans _ u _ m,(r _ (h.trans _ u _ m)).mp m⟩,
    fun m => (r _ m.1).mpr m.2⟩⟩

end Stocks
end IU13B1.Neeman
