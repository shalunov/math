import NativeNiceTable1634

/-! Uniformly capture a probe on an aleph-one sized family of
conditions, retaining the actual conditions for the later erasure step. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
namespace IU1634.Native
open IU16410 (ZFCModel ordered_inj)
open IU16410.CohenRealization IU16410.ZFCModel IU11121.Forcing
open IU16410.Construct (join join_iff join_bound)
noncomputable section
namespace Lock
variable {V : ZFCModel.{0}} {T B k K A d r i p q t : V.obj}
variable {v : Scale V} {D : Orders v}

open IU1634.Syntax.LMSW (tri)
variable {P Q : Poset V} {o a : V.obj}

def Total (P : Poset V) (o a A B p : V.obj) :=
  ∀ q, Refines P q p → ∀ x, V.mem x A →
    ∃ t y, Refines P t q ∧ V.mem y B ∧ mark P o a t x y

def Covers (P : Poset V) (o a A B z S : V.obj) :=
  ∀ q, Refines P q z → ∀ x, V.mem x A →
    ∃ t y, V.mem t S ∧ V.mem y B ∧ mark P o a t x y ∧ Compatible P q t

theorem Layer.capture (l : Layer P Q) (v : Scale V) (c : Coded V P) (d : Coded V Q)
    (cl : ClosedAt Q V.omegaOne) (sz : V.AtMost A V.omegaOne)
    (hp : P.valid p) (u : Total P o a A B p) :
    ∃ z S, Refines P z p ∧ V.AtMost S V.omegaOne ∧ (∀ t, V.mem t S → P.valid t) ∧
      Covers P o a A B z S := by
  obtain ⟨S,s,r,m⟩ := l.maximal_items c d p o a A B
  have count := l.item_bound v sz s r
  obtain ⟨C,_,h,_⟩ := c
  obtain ⟨T,t,j⟩ := image_sub (fieldDF V false) S C (fun _ g => (h _).mpr (s _ g).1.1)
  obtain ⟨D,_,b,_⟩ := d
  obtain ⟨Y,g,y⟩ := image_sub (F:=fun i => l.top (π₀ V i))
    (fun i => l.formula (fieldDF V false i)) S D
    (fun _ h => (b _).mpr (l.valid _ (s _ h).1.1))
  have down (i) (hi : V.mem i Y) : Refines Q i (l.top p) := by
    obtain ⟨_,h,rfl⟩ := (g _).mp hi
    exact l.mono _ _ (s _ h).1
  have chain : Descending Q Y := by
    intro x z hx hz
    obtain ⟨i,hi,rfl⟩ := (g _).mp hx
    obtain ⟨k,hk,rfl⟩ := (g _).mp hz
    by_cases eq : i = k
    · subst k
      exact .inl (self (l.valid _ (s _ hi).1.1))
    exact (r _ _ hi hk eq).1
  obtain ⟨w,b,low⟩ := cl _ (l.valid _ hp) _ (IU16410.ZFCModel.trans y count) down chain
  obtain ⟨z,zp,eq⟩ := l.lift _ _ hp b
  refine ⟨z,T,zp,IU16410.ZFCModel.trans j count,?_,?_⟩
  · intro x hx
    obtain ⟨_,i,rfl⟩ := (t _).mp hx
    exact (s _ i).1.1
  intro q qz x hx
  obtain ⟨a',y,ar,hy,mv⟩ := u _ (qz.trans zp) x hx
  obtain ⟨t',f,clean⟩ := l.dense _ ar.1
  have tq := f.trans ar
  have choose := m _ _ _ ((tq.trans qz).trans zp) clean hx hy (InName.mono mv f)
  by_contra no
  apply no
  refine ⟨t',y,(t _).mpr ⟨_,choose ?_,π₀_pair _ _ _⟩,hy,InName.mono mv f,_,tq,self f.1⟩
  intro i hi
  simp only [Layer.apart,tri,arg,π₀_pair,π₁_pair]
  have qlow := l.mono _ _ (tq.trans qz)
  rw [eq] at qlow
  refine ⟨.inl (qlow.trans (low _ ((g _).mpr ⟨_,hi,rfl⟩))),?_⟩
  rintro rfl ⟨a,aq,ai⟩
  have e := s _ hi
  exact no ⟨_,_,(t _).mpr ⟨_,hi,rfl⟩,e.2.2.2.1,e.2.2.2.2,_,aq.trans tq,ai⟩

theorem footprint (ik : V.InfiniteCard k) (sz : V.AtMost A k)
    (h : ∀ q, V.mem q A → D.plain.valid q) :
    ∃ Z, V.AtMost Z k ∧ ∀ p, V.mem p A → V.sub (dom V p) Z := by
  have w (q) (hq : V.mem q A) := IU16410.ZFCModel.trans
    (row_data ⟨V.omega_card,.inl rfl⟩ V.laws.omegaOne_spec (pieces (h _ hq)).inner).dom
    (sub_bound (inf_sub ik))
  obtain ⟨Z,z,u⟩ := fold (domDF V) ik sz w
  exact ⟨Z,z,fun _ hp _ g => (u _).mpr ⟨_,hp,g⟩⟩

theorem capture {o a : V.obj} (hp : D.plain.valid p) (u : Total D.plain o a V.omegaOne V.omegaTwo p) :
    ∃ z S Z, Refines D.plain z p ∧ V.AtMost Z V.omegaOne ∧
      (∀ t, V.mem t S → V.sub (dom V t) Z) ∧ Covers D.plain o a V.omegaOne V.omegaTwo z S := by
  obtain ⟨l⟩ := plain_layer D
  obtain ⟨z,S,b,t,w,r⟩ := l.capture v D.ground_codes.plain (row_coded _ _ _ _)
    (outer_closed v) (V.refl_bound _) hp u
  obtain ⟨Z,y,f⟩ := footprint (inf_one V) t w
  exact ⟨z,S,Z,b,y,f,r⟩
end Lock
end
end IU1634.Native
