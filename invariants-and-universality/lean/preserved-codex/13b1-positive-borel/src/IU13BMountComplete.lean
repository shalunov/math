import IU13BMountSequence
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}

def CompleteIn (M : ZFCModel.{0}) (X κ Λ K w : M.obj) :=
  ∀ C, M.mem C X → ∀ u, M.mem u X → ∀ l, M.mem l X →
    MapInRank M X w C u → MapInRank M X w Λ l → LiftedSeq M X w Λ K u l →
      ∃ v, M.mem v X ∧ MapInRank M X w κ v ∧ BaseSeq M X w κ u v

theorem complete_iff (h : FiniteCore M X) (kx : M.mem κ X) (lx : M.mem Λ X) (tx : M.mem K X) :
    CompleteIn M X κ Λ K M.omega ↔ StageComplete M X κ Λ K := by
  constructor
  · intro r C u l c a b m q t
    obtain ⟨v,d,s,y⟩ := r _ c _ a _ b ((mapInRank_iff h.trans h.nat c a).mpr m)
      ((mapInRank_iff h.trans h.nat lx b).mpr q) ((lifted_iff h lx tx a c m).mpr t)
    exact ⟨_,d,(mapInRank_iff h.trans h.nat kx d).mp s,(base_iff h kx a c m).mp y⟩
  intro r C c u a l b m q t
  have um := (mapInRank_iff h.trans h.nat c a).mp m
  obtain ⟨v,d,s,y⟩ := r C u l c a b um ((mapInRank_iff h.trans h.nat lx b).mp q)
    ((lifted_iff h lx tx a c um).mp t)
  exact ⟨_,d,(mapInRank_iff h.trans h.nat kx d).mpr s,(base_iff h kx a c um).mpr y⟩

theorem complete_adm (M : ZFCModel.{0}) :
    Adm M (fun X s => CompleteIn M X (s 6) (s 7) (s 8) (s 9)) := by
  have o := ordered_test M 5 3 4 (by decide) (by decide) (by decide)
  have e := graphIn_adm_wide M 15 11 3 4 (by decide) (by decide) (by decide)
  have g := graphIn_adm_wide M 15 8 5 14 (by decide) (by decide) (by decide)
  have a := prefix_adm M 7 12 3 14 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have b := prefix_adm M 6 13 3 4 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  have f := adm_map_high M 9 10 11 (by decide) (by decide) (by decide)
  have l := adm_map_high M 9 7 12 (by decide) (by decide) (by decide)
  have m := adm_map_high M 9 6 13 (by decide) (by decide) (by decide)
  have h := ((member M 3 9).imp ((e.and ((o.and ((g.and a).some 14)).some 5)).some 4)).all 3
  have q := ((member M 3 9).imp ((e.and b).some 4)).all 3
  exact (((f.imp (l.imp (h.imp ((m.and q).some 13)))).all 12).all 11).all 10

theorem StageComplete.image (h : StageComplete M Y κ ρ K) (y : FiniteCore M Y)
    (e : Elementary M Y X σ) (tx : M.isTrans X)
    (ky : M.mem κ Y) (ry : M.mem ρ Y) (ty : M.mem K Y) :
    StageComplete M X (M.app σ κ) (M.app σ ρ) (M.app σ K) := by
  let a := fun i : Nat => if i = 6 then κ else if i = 7 then ρ else K
  have mem i (_ : i < 9) : M.mem (a i) Y := by
    unfold a
    split
    · exact ky
    split
    · exact ry
    exact ty
  have q : CompleteIn M Y κ ρ K M.omega ↔
      CompleteIn M X (M.app σ κ) (M.app σ ρ) (M.app σ K) (M.app σ M.omega) :=
    elementary_transfer_parameters e (complete_adm M) 9 a y.nat mem
  rw [image_omega e y.trans tx y.nat] at q
  exact (complete_iff (y.up e tx) (e.1.2 _ ky).1 (e.1.2 _ ry).1 (e.1.2 _ ty).1).mp
    (q.mp ((complete_iff y ky ry ty).mpr h))
end IU13B1.Neeman
