import IU13BNativeRule5QuotientValues
import IU13BNativeRule5DeriveRepresentative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5
variable {V : ZFCModel.{0}}

/-- The comparison part of Scope.Collapse on the uncollapsed image. -/
def QuotientComparison (V : ZFCModel.{0}) (Ambient τ E P c : V.obj) : Prop :=
  ∀ p, V.mem p P → ∀ q, V.mem q P → ∀ x y, V.atPair c p x → V.atPair c q y →
    (x = y ↔ Scope.Test V Ambient V.empty V.one V.two τ E p q) ∧
    (V.mem x y ↔ Scope.TestMem V Ambient V.empty V.one V.two τ E p q)

theorem QuotientValues.comparison
    {δ H Ambient X Y j τ α W N L Wr I E U A P Z c : V.obj}
    (qv : QuotientValues V Ambient τ α A E j P Z c)
    (d : Inaccessible V δ) (h : levels V δ H)
    (tr : V.isTrans Ambient) (incl : V.sub (V.app H δ) Ambient)
    (td : V.mem τ δ) (ad : V.mem α δ) (ha : Inaccessible V α) (wa : levels V α W)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (inc : V.sub (V.app H δ) X) (load : V.sub (V.app W α) Y)
    (ns : SupportStock V V.two τ (V.app N V.two))
    (ls : SupportStock V V.two α (V.app L V.two))
    (er : V.mem E (V.app H δ)) (tower : ActualDerivedTower V N L j I E U)
    (nr : V.mem N (V.app H δ)) (nm : V.Map N V.omega Wr)
    (ar : V.mem A (V.app H δ)) :
    QuotientComparison V Ambient τ E P c := by
  have edge (f a x) (pp : V.mem (V.ordered f a) P) :
      V.atPair c (V.ordered f a) x ↔ V.atPair (V.app j f) a x := by
    obtain ⟨g,_,b,_,D,_,ds,gm,_,eq⟩ := (qv.stock _).mp pp
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    have dr := rank_subset_mem h (h.ordinals d.1.1 (at_top _ _) _ td) ds
    have fx := inc _ (rank_map_mem d h dr ar gm)
    rw [qv.graph _ pp]
    constructor
    · rintro ⟨f',a',t,pe,jf,read⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) pe
      rw [← map_at e.1 jf] at read
      exact read
    · exact fun read => ⟨_,_,_,rfl,(e.1.2 _ fx).2,read⟩
  intro p pp q qp x y px qy
  obtain ⟨f,_,a,aa,D,_,ds,fm,_,rfl⟩ := (qv.stock _).mp pp
  obtain ⟨g,_,b,ba,G,_,gs,gm,_,rfl⟩ := (qv.stock _).mp qp
  obtain ⟨eq,mem⟩ := derive_scoped_tests d h tr incl td ad ha wa e tx ty inc load ns ls er tower nr nm
    ar ⟨D,ds,fm⟩ ⟨G,gs,gm⟩ aa ba
  have row (R : V.obj → V.obj → Prop) :
      R x y ↔ ∃ u v, V.atPair (V.app j f) a u ∧ V.atPair (V.app j g) b v ∧ R u v := by
    refine ⟨fun r => ⟨_,_,(edge _ _ _ pp).mp px,(edge _ _ _ qp).mp qy,r⟩,?_⟩
    rintro ⟨u,v,fu,gv,uv⟩
    rw [← map_at qv.map ((edge _ _ _ pp).mpr fu),← map_at qv.map ((edge _ _ _ qp).mpr gv),
      map_at qv.map px,map_at qv.map qy] at uv
    exact uv
  exact ⟨(row Eq).trans eq.symm,(row V.mem).trans mem.symm⟩

theorem QuotientValues.seed_ordinals {δ H X Y j Ambient E τ α A P Z c : V.obj}
    (qv : QuotientValues V Ambient τ α A E j P Z c)
    (d : Inaccessible V δ) (h : levels V δ H) (incl : V.sub (V.app H δ) Ambient)
    (td : V.mem τ δ) (ar : V.mem A (V.app H δ)) (ka : V.sub τ A)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (inc : V.sub (V.app H δ) X) (sub : V.sub α (V.app j τ))
    (seed : ∀ D a, V.sub D τ → V.mem a α →
      (Scope.SeedMember V Ambient V.empty V.one E D a ↔ V.mem a (V.app j D))) :
    V.sub α Z := by
  have kr := h.ordinals d.1.1 (at_top _ _) _ td
  obtain ⟨f,r⟩ := V.relate τ A (V.env τ) (fun q => q 1 = q 0) (by sets16410)
  change V.Rel τ A f (fun i y => y = i) at r
  have fm := (r.map (fun i ik => ⟨i,ka _ ik,rfl,fun _ _ eq => eq⟩)).1
  have fr := rank_map_mem d h kr ar fm
  have fx := inc _ fr
  have kx := inc _ kr
  have adm : Emb.Adm V (fun X q => ∀ b, V.mem b X → V.mem b (q 1) → DeriveEdge V X (q 0) b b) :=
    ((Emb.member V 3 1).imp (derive_edge_adm V 0 3 3 (by decide) (by decide) (by decide))).all 3
  have target := (e.transfer3 adm fx kx kx).mp
    (fun b bx bk => (derive_edge_iff tx fx bx bx).mpr ((r.2 b b bk (ka _ bk)).mpr rfl))
  intro a aa
  have ds : V.sub τ τ := fun _ u => u
  have pp := (qv.stock (V.ordered f a)).mpr
    ⟨_,incl _ fr,_,aa,_,incl _ kr,ds,fm,(seed _ _ ds aa).mpr (sub _ aa),rfl⟩
  have ay := ty _ (e.1.2 _ kx).1 _ (sub _ aa)
  have read := (derive_edge_iff ty (e.1.2 _ fx).1 ay ay).mp (target _ ay (sub _ aa))
  have ca := (qv.graph _ pp _).mpr ⟨_,_,_,rfl,(e.1.2 _ fx).2,read⟩
  exact (map_at qv.map ca) ▸ (qv.map.2 _ pp).1

end IU13B1.RankClock.Rule5
