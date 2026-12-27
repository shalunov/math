import FrameStep1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.History
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {V F N W U P J D A B H : M.obj}

def FrameClosed (M : ZFCModel.{0}) (V F H : M.obj) :=
  ∀ C i j p q, M.mem C F → M.mem i M.omega → M.mem j M.omega → M.mem p H → M.mem q H →
    ∃ r, M.mem r H ∧ RowFill M V C i j p q r

def FrameInstruction (M : ZFCModel.{0}) (V x r : M.obj) :=
  ∃ a b i j C t p q, x = M.ordered a t ∧ t = M.ordered p q ∧
    a = M.ordered b C ∧ b = M.ordered i j ∧ RowFill M V C i j p q r

theorem frame_rules (cal : Calculus M X V F) (v : ∀ p, M.mem p A ↔ M.Map p W V)
    (d : M.Product M.omega M.omega D) (h : M.Product D F P) :
    ∃ R, System M A P R ∧
      ∀ H, M.sub H A → ClosedRules M A P R H → FrameClosed M V F H := by
  obtain ⟨T,t⟩ := M.cartesian A A
  obtain ⟨Z,z⟩ := M.cartesian P T
  obtain ⟨L,l⟩ := M.relate Z A (M.env V)
    (fun s => FrameInstruction M (s 2) (s 0) (s 1))
    (by unfold FrameInstruction RowFill Fill ExceptAt; sets16410)
  change M.Rel Z A L (FrameInstruction M V) at l
  obtain ⟨R,m,g⟩ := ZFCModel.select l (fun x hx => by
    obtain ⟨a,b,ha,hb,rfl⟩ := (z _).mp hx
    obtain ⟨u,C,hu,hc,rfl⟩ := (h _).mp ha
    obtain ⟨i,j,hi,hj,rfl⟩ := (d _).mp hu
    obtain ⟨p,q,hp,hq,rfl⟩ := (t _).mp hb
    obtain ⟨r,mr,c⟩ := fill_frame cal hc hi hj ((v _).mp hp) ((v _).mp hq)
    exact ⟨r,(v _).mpr mr,_,_,_,_,_,_,_,_,rfl,rfl,rfl,rfl,c⟩)
  have out (C i j p q) (hc : M.mem C F) (hi : M.mem i M.omega) (hj : M.mem j M.omega)
      (hp : M.mem p A) (hq : M.mem q A) :
      ∃ r, M.mem r A ∧ Rule M R (tag M i j C) p q r ∧ RowFill M V C i j p q r := by
    have code := prod_hit z (prod_hit h (prod_hit d hi hj) hc) (prod_hit t hp hq)
    obtain ⟨_,_,_,_,_,_,_,_,eq,rfl,rfl,rfl,u⟩ := g _ code
    obtain ⟨a,b⟩ := ordered_inj eq
    obtain ⟨c,rfl⟩ := ordered_inj a
    obtain ⟨rfl,rfl⟩ := ordered_inj c
    obtain ⟨rfl,rfl⟩ := ordered_inj b
    exact ⟨_,(m.2 _ code).1,⟨_,_,rfl,rfl,(m.2 _ code).2⟩,u⟩
  refine ⟨R,⟨?_,?_⟩,?_⟩
  · rintro _ _ _ _ _ ⟨_,_,rfl,rfl,b⟩ ⟨_,_,rfl,rfl,c⟩
    exact (map_at m b).symm.trans (map_at m c)
  · intro p hp
    have o := M.laws.infinity.1.1
    obtain ⟨r,hr,a,b⟩ := out _ _ _ _ _ cal.top o o hp hp
    have e := keep_frame cal ((v _).mp hp) ((v _).mp hr) o b
    subst r
    exact ⟨_,prod_hit h (prod_hit d o o) cal.top,a⟩
  · intro H s c C i j p q hc hi hj hp hq
    obtain ⟨r,hr,a,b⟩ := out C i j p q hc hi hj (s _ hp) (s _ hq)
    exact ⟨r,c _ _ _ _ (prod_hit h (prod_hit d hi hj) hc) hp hq hr a,b⟩

theorem close_frames (cal : Calculus M X V F) (v : ∀ p, M.mem p A ↔ M.Map p W V)
    (small : M.AtMost F M.K) (b : M.AtMost B M.K) (s : M.sub B A) :
    ∃ H, M.sub B H ∧ M.sub H A ∧ M.AtMost H M.K ∧ FrameClosed M V F H := by
  obtain ⟨D,d⟩ := M.cartesian M.omega M.omega
  obtain ⟨P,p⟩ := M.cartesian D F
  obtain ⟨R,r,w⟩ := frame_rules cal v d p
  have k := M.laws.K_spec.1
  obtain ⟨H,u,t,m,c⟩ := r.hull k (prod_size k p
    (ZFCModel.trans (M.omega_square d) (omega_le k)) small) b s
  exact ⟨H,u,t,m,w H t c⟩

end IU1796.History
