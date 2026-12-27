import IU11121Telescoping
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}
variable {D E F K M L : N V} {l h o z : V.obj}

def Charge (V : ZFCModel.{0}) (m l k x y d w : V.obj) :=
  ∃ r s z a h i j t, NatMul V.toSets m (V.succ k) r ∧ NatMul V.toSets x r s ∧
    NatMul V.toSets d k z ∧ NatAdd V.toSets y z a ∧ NatMul V.toSets a r h ∧
    NatMul V.toSets w l i ∧ NatMul V.toSets i k j ∧ NatAdd V.toSets h j t ∧ V.sub s t

theorem dCharge (V : ZFCModel.{0}) (m l k x y d w : Nat) :
    V.D (fun e => Charge V (e m) (e l) (e k) (e x) (e y) (e d) (e w)) := by
  unfold Charge
  cellCode V

theorem charge_iff :
    Charge V M.val L.val K.val A.val B.val (debit V).val ((1+1 : N V)).val ↔ Budget M L K A B := by
  unfold Charge
  rw [← next_val]
  constructor
  · rintro ⟨r,s,z,a,h,i,j,t,p,q,e,f,g,k,l,u,b⟩
    obtain rfl := mul_iff.mp p
    obtain rfl := mul_iff.mp q
    obtain rfl := mul_iff.mp e
    obtain rfl := add_iff.mp f
    obtain rfl := mul_iff.mp g
    obtain rfl := mul_iff.mp k
    obtain rfl := mul_iff.mp l
    obtain rfl := add_iff.mp u
    exact N.sub.mpr b
  · intro h
    exact ⟨_,_,_,_,_,_,_,_,mul_iff.mpr rfl,mul_iff.mpr rfl,mul_iff.mpr rfl,add_iff.mpr rfl,
      mul_iff.mpr rfl,mul_iff.mpr rfl,mul_iff.mpr rfl,add_iff.mpr rfl,N.sub.mp h⟩

def Joined (V : ZFCModel.{0}) (w k t : V.obj) :=
  ∀ r, V.mem r t ↔ ∃ i a, V.mem i k ∧ V.atPair w i a ∧ V.mem r a

theorem joined_iff (mw : V.Map w V.omega b) (hk : V.mem k V.omega) :
    Joined V w k t ↔ ∀ r, V.mem r t ↔ ∃ i, V.mem i k ∧ V.mem r (V.app w i) := by
  refine forall_congr' fun r => iff_congr Iff.rfl ?_
  constructor
  · rintro ⟨i,a,hi,ia,ra⟩
    exact ⟨i,hi,(map_at mw ia).symm ▸ ra⟩
  · rintro ⟨i,hi,m⟩
    exact ⟨_,_,hi,(mw.2 _ (V.omega_ord.1 _ hk _ hi)).2,m⟩

theorem joined_first (mw : V.Map w V.omega b) : Joined V w (V.succ V.empty) (V.app w V.empty) := by
  apply (joined_iff (V := V) mw (V.laws.infinity.1.2 _ V.laws.infinity.1.1)).mpr
  intro r
  exact ⟨fun h => ⟨_,(V.mem_succ _ _).mpr (.inr rfl),h⟩,fun ⟨i,hi,h⟩ =>
    ((Forcing.one_iff V.laws _).mp hi) ▸ h⟩

theorem joined_succ (mw : V.Map w V.omega b) (hk : V.mem k V.omega)
    (j : Joined V w k a) (un : UnionOf V.toSets a (V.app w k) t) : Joined V w (V.succ k) t := by
  apply (joined_iff (V := V) mw (V.laws.infinity.1.2 _ hk)).mpr
  intro r
  rw [un,(joined_iff (V := V) mw hk).mp j]
  constructor
  · rintro (⟨i,ik,h⟩|h)
    · exact ⟨i,(V.mem_succ _ _).mpr (.inl ik),h⟩
    · exact ⟨k,(V.mem_succ _ _).mpr (.inr rfl),h⟩
  · rintro ⟨i,ik,h⟩
    rcases (V.mem_succ _ _).mp ik with l|rfl
    · exact .inl ⟨i,l,h⟩
    · exact .inr h

end
end IU11121.ProductSpace

