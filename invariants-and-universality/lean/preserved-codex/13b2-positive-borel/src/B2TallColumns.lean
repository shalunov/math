import B2ColumnLimits
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13000000
open IU16410 IU16410.ZFCModel IU11121.Forcing IU11121.Extension IU13B2.Dyadic.Cross
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {O : IU11121.Forcing.Order V.toSets} {S : Set V.obj}
variable {B x y a b c u v k X Y T f α β γ τ ρ ξ : V.obj}
variable {M : Presentation O} {g : Generic O S}
variable {s t : Nat → V.obj}
open IU16410.ZFCModel.Bank13B2 StemCode Rise
variable {π A U D H L R Q K Z P F N W : V.obj}

open IU13B1.Large
variable {J : V.obj → Prop} {i j Z E G : V.obj}

structure tallColumns (V : ZFCModel.{0}) (B γ : V.obj) (J : V.obj → Prop) : Prop where
  cap : V.Ordinal γ
  bound : V.sub B γ
  high : ∀ i, J i → V.Ordinal i ∧ V.mem γ i
  length : longBlocks V J
  vertical : verticalClass V B J
  horizontal : tupleClass V B J

theorem tallColumns.limit (l : tallColumns V B γ J) (x : J i) :
    ¬ ∃ k, V.mem k i ∧ i = V.succ k := by
  have o := (l.high _ x).1
  obtain ⟨f,Y,m,e,_⟩ := l.length _ i V.omega_ord o
  obtain ⟨y,t⟩ := e _ V.laws.infinity.1.1
  exact l.vertical.limit x y t o (l.high _ y).1

theorem tallColumns.tail (l : tallColumns V B γ J)
    (a : ∀ i, J i → V.mem B i) : sharpEMTailTest V B J := by
  refine ⟨⟨γ,l.cap,l.bound,fun i w =>
    ⟨(l.high _ w).1,(l.high _ w).2,l.limit w⟩⟩,l.length,l.vertical,?_⟩
  intro j j₀ U O C E S g i p n u z t h k b c m r v
  apply l.horizontal _ j₀ _ _ _ _ _ g _ p.1 p.2 n u z t h k b c m r
  intro x w
  rcases v x w with ⟨y,e⟩|⟨q,eq,y,s⟩
  · exact .inl ⟨y,e.elim (fun e' => e'.symm ▸ a _ p.1) id⟩
  exact .inr ⟨q,eq,y.symm,s.symm⟩

variable {κ : V.obj}
variable (h : Inaccessible V κ) (v : levels V κ H)
local notation "W₁" => rankModel h v

theorem sizeKappaGood.tall (u : sizeKappaGood V κ) (B γ : (W₁).obj)
    (o : (W₁).Ordinal γ) (a : (W₁).sub B γ) :
    ∃ J, tallColumns W₁ B γ J := by
  have g := ordinal_in_actual_rank h.1.1 v (at_top _ _) ((RankSets.ordinal_iff h v γ).mp o) γ.property
  have z := (RankSets.sub_iff h v _ _).mp a
  obtain ⟨X,J,p,l⟩ := u B.val (fun _ b => h.1.1.1 _ g _ (z _ b))
  obtain ⟨I,x,y,k⟩ := large_final_part h p.ordinals l g
  have t := p.thin x
  have m (i) (w : V.mem i I) : V.sub B.val i :=
    fun _ c => h.1.1.2.1 _ (t.ordinals _ w) _ (y _ w) _ (z _ c)
  exact ⟨fun i => V.mem i.val I,o,a,
    fun i b => ⟨(RankSets.ordinal_iff h v i).mpr (ord_mem h.1.1 (t.ordinals _ b)),y _ b⟩,
    rank_long_blocks h v t.ordinals k,t.rank_vertical h v m,t.rank_tuples h v m⟩

end IU13B2.Dyadic.InternalTree.Loom
