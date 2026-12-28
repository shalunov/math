import IU11121RowsPackedRealization
set_option maxHeartbeats 15000000
set_option maxRecDepth 5500
open IU16410 IU16410.ZFCModel
namespace IU11121.Spectra.FreshRows
open IU11121.ProductSpace IU11121.Extension IU11121.Forcing
open IU11121.Spectra.Recursive.Fresh
noncomputable section
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n l h z o m : V.obj}
variable {S T U A B C D E F G H I J K L X Y Z Q μ ν ρ : V.obj}
variable {W W' : ZFCModel.{0}} {R : RandomOver V W k} {R' : RandomOver V W' l}
variable {α β γ δ M : IU11121.ProductSpace.N V}

open IU11121.Spectra.Recursive
variable {A₁ B₁ C₁ x₁ y₁ v₁ : W.obj}
  {A₂ B₂ C₂ x₂ y₂ v₂ G₂ : W'.obj}


open IU11121.InternalTree
local notation "Iℕ" => IU11121.ProductSpace.N
variable {κ : Measured.Kind} {N Φ P : V.obj}
variable {R : V.obj} {side : Bool}

def ExactTail (V : ZFCModel.{0}) (f q : V.obj) :=
  ∀ z, V.mem z q ↔ ∃ a : Iℕ V, ∀ b : Iℕ V, a ≤ b → V.mem z (V.app f b.val)

theorem exact_sample (cq : InternalTree.Condition V.toSets κ Φ N q)
    (cs : ∀ n : Iℕ V, InternalTree.Condition V.toSets κ Φ N (V.app f n.val))
    (s : FusionSample V κ N f q)
    (guard : ∀ a : Iℕ V, Guarded V q (V.app f a.val) a.val) :
    ExactTail V f q := by
  intro z
  refine ⟨guarded_eventual (self_change V) (seq:=fun n => V.app f n.val) cq cs guard z,?_⟩
  rintro ⟨i,last⟩
  obtain ⟨_,_,tr,_⟩ := cs i
  obtain ⟨_,mm⟩ := tr.1
  obtain ⟨x,mx,rfl⟩ := mm.1 _ (last i le_rfl)
  obtain ⟨k,nx⟩ := labelled tr mx
  let a : Iℕ V := ⟨k,nx.1⟩
  obtain ⟨n,ln,eq⟩ := s ((i+a)+1)
  have kl : V.mem k ((i+a)+1).val := ProductSpace.N.lt.mp
    ((le_add_of_nonneg_left (a:=a) (ProductSpace.N.nonneg i)).trans_lt (plus_incr _ ProductSpace.N.one_pos))
  have le := (le_add_of_nonneg_right (a:=i) (ProductSpace.N.nonneg a)).trans
    ((plus_incr _ ProductSpace.N.one_pos).le.trans ln)
  exact (eq _ _ nx kl _).mp (last n le)

theorem exact_prepared {car : V.obj} (std : StandardApp V) (sc : Scale V.toSets Φ N)
    (run : PreparedRun V κ Φ N car r f) :
    ∃ q, InternalTree.Condition V.toSets κ Φ N q ∧ ExactTail V f q := by
  obtain ⟨F,_,eq⟩ := fixed_map (V:=V) (I:=V.omega)
    ((V.laws.power_spec car car).mpr (fun _ m => m))
  have good : FusionRun V κ Φ N (V.app f (0:Iℕ V).val) r F f := by
    refine ⟨run.1,fun i => ⟨?_,(run.2 i).2⟩⟩
    have back : InternalTree.Refines V.toSets (V.app f i.val) (V.app f (0:Iℕ V).val) := by
      rcases eq_or_lt_of_le (ProductSpace.N.nonneg i) with e|hi
      · rw [e]; exact InternalTree.refl _ _
      exact ((run.2 i).2 _ (ProductSpace.N.lt.mp hi)).1
    obtain ⟨T,tr,nn,_,ms,l,ml,df⟩ := (run.2 i).1
    rw [eq _ i.num]
    exact ⟨T,tr,nn,back,ms,l,ml,change_decisions df back le_rfl (fun _ m => m)⟩
  obtain ⟨q,U,tr,s⟩ := fusion_sample std sc good
  have guard := sampled_guard good tr s
  have cq : InternalTree.Condition V.toSets κ Φ N q :=
    ⟨U,r,tr,sampled_norm good tr guard,
      sustained_positive tr.2.1 ProductSpace.N.one_pos (sampled_mass good tr s)⟩
  exact ⟨q,cq,exact_sample cq (fun n => (run.2 n).1.condition) s guard⟩

end
end IU11121.Spectra.FreshRows
