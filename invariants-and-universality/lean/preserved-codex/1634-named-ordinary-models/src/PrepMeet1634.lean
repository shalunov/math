import LocalDensity1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet MixedBV.Ground MixedBV.Ground.Relative
universe u
variable {M l : ZFSet.{u}}

variable (B : Ground M l) {a b c t I R : ZFSet.{u}} {P : InternalForcing M}

def Schedule (M O H D I R z y : ZFSet.{u}) :=
  ∃ n ∈ M, ∃ x ∈ M, z = pair n x ∧ pair y x ∈ O ∧
    (pair x H ∈ O → ∀ i ∈ M, i ∈ I → pair i n ∈ D → pair i y ∈ R)

include B in
theorem schedule_exists (v : Levels M l a b c t) (h : IsCohen M t a P)
    (hi : I ∈ M) (small : Below M I omega) (hr : R ∈ M) (p : P.Conditions)
    (dense : ∀ i ∈ I, ∀ x : P.Conditions, P.le x p →
      ∃ y : P.Conditions, P.le y x ∧ pair i y.val ∈ R) :
    ∃ Z ∈ M, ∃ s : Descent P Z, s.term 0 = p ∧
      ∀ i ∈ I, ∃ n, pair i (s.term n).val ∈ R := by
  obtain ⟨D,hD,k⟩ := small
  let C := prod omega P.carrier
  let E := relation C P.carrier (Schedule M P.orderCode p.val D I R)
  have m := B.space.prod B.nat P.carrier_mem
  have hp := P.down P.carrier_mem p.property
  have ho := P.order_mem
  have e : E ∈ M := B.rel m P.carrier_mem (by unfold Schedule; internal_def)
  obtain ⟨F,hf,w,r⟩ := Ranked.pick B (B.prep_rank v h) m e (by
    intro z hz
    obtain ⟨n,hn,x,hx,rfl⟩ := mem_prod.mp hz
    have nn := B.transitive B.nat hn
    have xm := P.down P.carrier_mem hx
    let u : P.Conditions := ⟨x,hx⟩
    by_cases q : P.le u p ∧ ∃ i ∈ I, pair i n ∈ D
    · obtain ⟨l,i,j,d⟩ := q
      obtain ⟨y,s,t⟩ := dense i j u l
      exact ⟨_,y.property,rel_mem.mpr ⟨hz,y.property,_,nn,_,xm,rfl,s,
        fun _ _ _ _ g => (k.2 _ _ _ d g) ▸ t⟩⟩
    exact ⟨_,hx,rel_mem.mpr ⟨hz,hx,_,nn,_,xm,rfl,P.refl u,
      fun l i _ j g => (q ⟨l,i,j,g⟩).elim⟩⟩)
  obtain ⟨Z,hZ,u,o,f⟩ := B.iterate P.carrier_mem hf p.property w
  have step {n x y} (hn : n ∈ omega) (k : pair n x ∈ Z) (l : pair (insert n n) y ∈ Z) :
      pair y x ∈ P.orderCode ∧ (pair x p.val ∈ P.orderCode →
        ∀ i ∈ M, i ∈ I → pair i n ∈ D → pair i y ∈ R) := by
    obtain ⟨_,_,n',_,x',_,j,g⟩ := rel_mem.mp (r (f n hn x y k l))
    obtain ⟨rfl,rfl⟩ := pair_inj.mp j
    exact g
  have s : Descent P Z := ⟨u,fun _ hn _ _ a b => (step hn a b).1⟩
  have z : s.term 0 = p := Subtype.ext (func_single u (s.at_term 0) o)
  refine ⟨Z,hZ,s,z,fun i d => ?_⟩
  obtain ⟨n,w,_⟩ := k.1.2 _ d
  obtain ⟨m,rfl⟩ := numbered (pair_mem_prod.mp (k.1.1 w)).2
  have l : P.le (s.term m) p := z ▸ s.le (Nat.zero_le m)
  exact ⟨m+1,(step (number_mem m) (s.at_term m) (s.at_term (m+1))).2 l i
    (B.transitive hi d) d w⟩

include B in
theorem prep_meet (v : Levels M l a b c t) (h : IsCohen M t a P)
    (hi : I ∈ M) (small : Below M I omega) (hr : R ∈ M)
    {G : Set P.Conditions} (g : Generic P G) (p : P.Conditions) (hp : p ∈ G)
    (dense : ∀ i ∈ I, ∀ x : P.Conditions, P.le x p →
      ∃ y : P.Conditions, P.le y x ∧ pair i y.val ∈ R)
    (mono : ∀ i ∈ I, ∀ x y : P.Conditions, P.le y x → pair i x.val ∈ R → pair i y.val ∈ R) :
    ∃ q ∈ G, P.le q p ∧ ∀ i ∈ I, pair i q.val ∈ R := by
  let d := fun q => ∀ i ∈ M, i ∈ I → pair i q ∈ R
  have hd : ZFSet.sep d P.carrier ∈ M := B.sep P.carrier_mem (by unfold d; internal_def)
  obtain ⟨q,u,l,r⟩ := ground_meet_below B g hd p hp (by
    intro x xp
    obtain ⟨Z,hZ,s,e,k⟩ := schedule_exists B v h hi small hr x (fun i j t a =>
      dense i j t (P.trans (p := t) (q := x) (r := p) a xp))
    obtain ⟨y,_,z⟩ := prep_fusion B v h hZ s
    refine ⟨y,e ▸ z 0,mem_sep.mpr ⟨y.property,?_⟩⟩
    intro i _ j
    obtain ⟨n,r⟩ := k i j
    exact mono _ j _ _ (z n) r)
  exact ⟨q,u,l,fun i j => (mem_sep.mp r).2 i (B.transitive hi j) j⟩

end IU1634.Internal
