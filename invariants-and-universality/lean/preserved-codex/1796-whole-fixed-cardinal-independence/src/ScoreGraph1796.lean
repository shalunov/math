import VectorCodes1796

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
set_option maxRecDepth 8000

namespace IU1796.Lower
open IU16410 IU16410.ZFCModel IU16410.SINMetric IU16411 IU1796.Ground IU1796.History Classical
variable {M : ZFCModel.{0}} {X k : M.obj}

variable {s : ScalarSystem M} {W F E H : M.obj}

def Scores (s : ScalarSystem M) (W E : M.obj) :=
  ∀ x w : Vec s W, ∀ a, M.mem a s.R → (Ground.Mult M E x.raw w.raw a ↔ (score x w).obj = a)

def Moments (o : Curve s) (W H : M.obj) :=
  ∀ x : Vec s W, ∀ a, M.mem a s.R → (M.atPair H x.raw a ↔ (moment o x).obj = a)

theorem score_graph (h : Bank s W F) : ∃ E, Scores s W E := by
  obtain ⟨C,c⟩ := M.cartesian F F
  obtain ⟨E,e⟩ := M.relate C s.R
    (push M.empty (push M.omega (push W (push s.Q (push s.R (push s.f (push F (M.env s.g))))))))
    (fun u => ∃ x w z, u 0 = M.ordered x w ∧ M.mem z (u 8) ∧
      Total M (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) z (u 1) ∧
      ∀ i a b d l, M.atPair x i a → M.atPair w i b → Ground.Mult M (u 9) a a d →
        Ground.Mult M (u 9) b d l → M.atPair z i l)
    (by unfold Ground.Mult
        repeat first | apply dTotal | apply D.atom | apply D.atPair | apply D.orderedEq |
          apply D.both | apply D.imp | apply D.some | apply D.every)
  change M.Rel C s.R E (fun q y => ∃ x w z, q = M.ordered x w ∧ M.mem z F ∧
      Total M M.empty M.omega W s.Q s.R s.f z y ∧
      ∀ i a b d l, M.atPair x i a → M.atPair w i b → Ground.Mult M s.g a a d →
        Ground.Mult M s.g b d l → M.atPair z i l) at e
  refine ⟨E,?_⟩
  intro x w a ha
  obtain ⟨v,eq,t⟩ := score_read x w
  have r := e.2 _ _ (prod_hit c (h.contains x) (h.contains w)) ha
  constructor
  · rintro ⟨_,rfl,b⟩
    obtain ⟨_,_,z,f,hz,j,k⟩ := r.mp b
    obtain ⟨rfl,rfl⟩ := ordered_inj f
    obtain ⟨z,rfl⟩ := (h _).mp hz
    have d : z = v := by
      apply Vec.unique
      intro i hi
      rw [t _ hi]
      exact MagnitudeCut.unique (map_at z.map (k _ _ _ _ _ (x.map.2 _ hi).2 (w.map.2 _ hi).2
        ((val_product (x.get _ hi) (x.get _ hi)).mpr rfl)
        ((val_product (w.get _ hi) (x.get _ hi*x.get _ hi)).mpr rfl)))
    rw [← eq,← d]
    exact z.sum_eq ha j
  · rintro rfl
    refine ⟨_,rfl,r.mpr ⟨_,_,_,rfl,h.contains v,eq ▸ v.read.2.2,?_⟩⟩
    intro i u b d l hi hw g j
    have m := (pair_domain x.map hi).1
    rw [← map_at x.map hi] at g
    rw [← map_at w.map hw,← (val_product (x.get _ m) (x.get _ m)).mp g] at j
    rw [← (val_product (w.get _ m) (x.get _ m*x.get _ m)).mp j,← t _ m]
    exact (v.map.2 _ m).2

end IU1796.Lower
