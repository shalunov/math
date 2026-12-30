import IU13BMountTruthCodes
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a d z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

namespace Calculus
open HullCode
variable {f h b c d t' I' T' : M.obj}

open HullCode.Book

structure Agreement (M : ZFCModel.{0}) (P A C J : M.obj) : Prop where
  inside : M.mem J P
  graph : ∃ U, M.Map C U A
  choice : Chooses M A C
  same : ∀ D, M.mem D P → ∀ y, M.atPair J D y ↔ M.atPair C D y

theorem choose_together (p : Local M P) (ap : M.mem A P) :
    ∃ C J, Agreement M P A C J := by
  obtain ⟨W,wp,z⟩ := p.internal_power ap
  obtain ⟨V,vp,v⟩ := p.sep wp ap (fun X _ D => ∃ y, M.mem y X ∧ M.mem y D)
    ((member M 3 4).some 3)
  obtain ⟨J,jp,m,d⟩ := p.choice (fun _ _ D y => M.mem y D) (member M 5 4)
    V vp A ap A ap (by
      intro D dv
      obtain ⟨dw,y,_,yd⟩ := (v _).mp dv
      exact ⟨y,((z _).mp dw).2 _ yd,yd⟩)
  obtain ⟨U,u⟩ := M.cut (M.power A) (M.env A) (fun s => ∃ y, M.mem y (s 0)) (by sets16410)
  change ∀ D, M.mem D U ↔ M.mem D (M.power A) ∧ ∃ y, M.mem y D at u
  have exactD D : M.mem D V ↔ M.mem D P ∧ M.mem D U := by
    rw [v,z,u,M.laws.power_spec]
    exact ⟨fun ⟨⟨r,s⟩,y,_,t⟩ => ⟨r,s,y,t⟩,
      fun ⟨r,s,y,t⟩ => ⟨⟨r,s⟩,y,p.trans _ r _ t,t⟩⟩
  obtain ⟨R,r⟩ := M.relate U A (push P (M.env J)) (fun s =>
    M.mem (s 1) (s 0) ∧ (M.mem (s 0) (s 2) → M.atPair (s 3) (s 0) (s 1))) (by sets16410)
  change M.Rel U A R (fun D y => M.mem y D ∧ (M.mem D P → M.atPair J D y)) at r
  obtain ⟨C,g,c⟩ := select r (by
    intro D du
    by_cases dp : M.mem D P
    · have dv := (exactD D).mpr ⟨dp,du⟩
      exact ⟨_,(m.2 _ dv).1,d _ dv,fun _ => (m.2 _ dv).2⟩
    obtain ⟨t,y,yd⟩ := (u _).mp du
    exact ⟨y,(M.laws.power_spec _ _).mp t _ yd,yd,fun h => (dp h).elim⟩)
  refine ⟨C,J,jp,⟨U,g⟩,?_,?_⟩
  · intro D da ne
    have du := (u _).mpr ⟨(M.laws.power_spec _ _).mpr da,ne⟩
    exact ⟨(g.2 _ du).2,(c _ du).1⟩
  intro D dp y
  constructor
  · intro a
    have du := ((exactD D).mp (pair_domain m a).1).2
    have e := (map_at m ((c _ du).2 dp)).symm.trans (map_at m a)
    exact e ▸ (g.2 _ du).2
  intro a
  have du := (pair_domain g a).1
  exact (map_at g a) ▸ (c _ du).2 dp
end Calculus
end IU13B1.Neeman
