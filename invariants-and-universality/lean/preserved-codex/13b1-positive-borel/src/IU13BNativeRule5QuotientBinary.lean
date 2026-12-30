import IU13BNativeRule5QuotientCover

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000
set_option maxRecDepth 8000

open IU16410 IU16410.ZFCModel IU13B1.Large
namespace IU13B1.RankClock.Rule5.Labels
variable {V : ZFCModel.{0}}

def side (left : Bool) {A : Type} (x y : A) := if left then x else y

private def Pull (V : ZFCModel.{0}) (left : Bool) (K f i z : V.obj) :=
  ∀ p a b x, V.atPair K i p → p = V.ordered a b → V.atPair f (side left a b) x → z = x

private def PullIn (V : ZFCModel.{0}) (left : Bool) (X K f g : V.obj) :=
  ∀ i, V.mem i X → ∀ p, V.mem p X → ∀ a, V.mem a X → ∀ b, V.mem b X →
    ∀ x, V.mem x X → DeriveEdge V X K i p → DeriveOrdered V X p a b →
      DeriveEdge V X f (side left a b) x → DeriveEdge V X g i x

private theorem pull_adm (V : ZFCModel.{0}) (left : Bool) :
    Emb.Adm V (fun X q => PullIn V left X (q 0) (q 1) (q 2)) := by
  have k := derive_edge_adm V 0 3 4 (by decide) (by decide) (by decide)
  have p := derive_ordered_adm V 4 5 6 (by decide) (by decide) (by decide)
  have f : Emb.Adm V (fun X q => DeriveEdge V X (q 1) (side left (q 5) (q 6)) (q 7)) := by
    cases left
    · exact derive_edge_adm V 1 6 7 (by decide) (by decide) (by decide)
    · exact derive_edge_adm V 1 5 7 (by decide) (by decide) (by decide)
  have g := derive_edge_adm V 2 3 7 (by decide) (by decide) (by decide)
  exact (((((k.imp (p.imp (f.imp g))).all 7).all 6).all 5).all 4).all 3

/-- Pull either partial representative back along a single decoder.
Arbitrary defaults outside the relevant inputs make the pull total. -/
theorem pull_coordinate {δ H τ D K S f F A X Y j : V.obj}
    (left : Bool) (d : Inaccessible V δ) (h : levels V δ H)
    (kr : V.mem τ (V.app H δ)) (ar : V.mem A (V.app H δ)) (ne : ∃ x, V.mem x A)
    (ds : V.sub D τ) (km : V.Map K D S) (fm : V.Map f F A)
    (e : Elementary V X Y j) (tx : V.isTrans X) (ty : V.isTrans Y)
    (inc : V.sub (V.app H δ) X) (kx : V.mem K X) (fx : V.mem f X) :
    ∃ g, V.Map g τ A ∧
      ∀ i a b x, V.mem i Y → V.mem a Y → V.mem b Y →
        V.atPair (V.app j K) i (V.ordered a b) → V.atPair (V.app j f) (side left a b) x →
        V.atPair (V.app j g) i x := by
  obtain ⟨r,t⟩ := V.relate τ A (push K (V.env f))
    (fun q => Pull V left (q 2) (q 3) (q 0) (q 1))
    (by cases left <;> unfold Pull side <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> sets16410)
  change V.Rel τ A r (Pull V left K f) at t
  obtain ⟨g,gm,rule⟩ := select t (by
    intro i _
    rcases Classical.em (∃ p a b x, V.atPair K i p ∧ p = V.ordered a b ∧
      V.atPair f (side left a b) x) with yes|no
    · obtain ⟨p,a,b,x,ip,rfl,fx⟩ := yes
      refine ⟨x,(pair_domain fm fx).2,?_⟩
      rintro p u v y ep rfl fy
      have eq := (map_at km ip).symm.trans (map_at km ep)
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact (map_at fm fx).symm.trans (map_at fm fy)
    · obtain ⟨x,xa⟩ := ne
      exact ⟨x,xa,fun p a b z ip eq fz => (no ⟨p,a,b,z,ip,eq,fz⟩).elim⟩)
  have gx := inc _ (rank_map_mem d h kr ar gm)
  have src : PullIn V left X K f g := by
    intro i ix p px a ax b bx x xx edge ord val
    have sx : V.mem (side left a b) X := by cases left <;> first | exact ax | exact bx
    have ip := (derive_edge_iff tx kx ix px).mp edge
    have ik := ds _ (pair_domain km ip).1
    have eq := rule _ ik p a b x ip ((derive_ordered_iff tx px ax bx).mp ord)
      ((derive_edge_iff tx fx sx xx).mp val)
    exact (derive_edge_iff tx gx ix xx).mpr (eq ▸ (gm.2 _ ik).2)
  have target := (e.transfer3 (pull_adm V left) kx fx gx).mp src
  refine ⟨g,gm,?_⟩
  intro i a b x iy ay by' ip val
  have sy : V.mem (side left a b) Y := by cases left <;> first | exact ay | exact by'
  have py := derived_edge_mem ty (e.1.2 _ kx).1 ip
  have xy := derived_edge_mem ty (e.1.2 _ fx).1 val
  exact (derive_edge_iff ty (e.1.2 _ gx).1 iy xy).mp (target _ iy _ py _ ay _ by' _ xy
    ((derive_edge_iff ty (e.1.2 _ kx).1 iy py).mpr ip) ((derive_ordered_iff ty py ay by').mpr rfl)
    ((derive_edge_iff ty (e.1.2 _ fx).1 sy xy).mpr val))

end IU13B1.RankClock.Rule5.Labels
