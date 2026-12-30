import FirstJump.Internal.Estimates.Layout

/-! Consume the standard interleaved product null sets directly. Pair
covers can be taken from open covers of the interleaving. The conversion
to two independent RR lanes is proved using finite grid cardinalities. -/
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open RR.Internal RR.Internal.Listing
open FirstJump.Scalar.Internal
variable {U : Real M} {K n b : N M} {P : Real M → Prop}

def joined (P : Real M → Prop) (x y : Real M) := P (join x y)

theorem point_injective (c : Coins K) {i j : N M} (u : i < K) (v : j < K)
    (e : Agree (point c i) (point c j) c.width) : i = j := by
  have a := (Grid.digit_iff c v (point c i)).mpr
    ((cyl_eq e).trans ((Grid.digit_iff c v _).mp (point_id c v)))
  exact (point_id c u).symm.trans a

theorem grid_injective (g : Lottery.Grid 1 K) {s t : N M} (a : s < volume K 1)
    (b : t < volume K 1) (e : g.get s 0 = g.get t 0) : s = t := by
  apply g.lists.1 _ _ a b
  apply (g.lists.has a).eq (g.lists.has b)
  intro i l
  rw [anti (ltS.mp l) (zle _)]
  exact e

theorem joined_card (c : Coins K) (g : Lottery.Grid 1 K) (r : Region M P) :
    norm₁ K (volume K 1) (bits (observe c c g (joined P))) ≤ size P (ev c.width) := by
  let a := fun z => Cyl (join (point c (hi z)) (point c (g.get (lo z) 0))) (ev c.width)
  have d : Inside a := by
    let i := Num.norm (V.root M)
    exact graph_exists (cylD ((pointD c i.hi).join
      (pointD c (g.getD i.lo (Num.const 0)))) (Num.const _))
  have e : PairRegion M (joined P) := fun x y => r (x.join y)
  rw [←area_eq]
  apply (area_card (observeD c c g e) _ _).le (size_card r _) d
  · rintro _ ⟨s,j,_,⟨p,_⟩,rfl⟩
    exact ⟨join (point c j) (point c (g.get s 0)),by simp only [a,hi_cp,lo_cp],p⟩
  rintro _ _ ⟨s,j,u,⟨_,v⟩,rfl⟩ ⟨t,i,w,⟨_,q⟩,rfl⟩ f
  simp only [a,hi_cp,lo_cp] at f
  have z := agree_parts (agreeCyl (a:=join (point c j) (point c (g.get s 0)))
    (b:=join (point c i) (point c (g.get t 0))) (n:=ev c.width)
    (by rw [f];exact IU821FO.own _ _))
  have r₁ := point_injective c v q z.1
  have r₂ := grid_injective g u w (point_injective c (g.good u (next 0)) (g.good w (next 0)) z.2)
  rw [r₁,r₂]

theorem joined_price (r : Region M P) (l : Local (ev n) P) (p : Thin P b) :
    Thin (dual (joined P)) b := by
  obtain ⟨c,v⟩ := widthCoins n
  obtain ⟨g⟩ := has_grid (M:=M) 1 (pow n)
  have e : PairRegion M (joined P) := fun x y => r (x.join y)
  have a : PairLocal c.width c.width (joined P) := by
    rw [v]
    exact fun _ _ _ _ x y => l _ _ (join_agree x y)
  apply ((observe_reads g a).charge (observeD _ _ _ e) (dual_region e)).mpr
  have z := joined_card c g r
  rw [v] at z
  rw [v]
  exact ll (stretch_mono _ z) (clopen_price r l p)

theorem joined_null {E : Real M → Real M → Prop}
    (p : NullSet (fun x => E (evenTape x) (oddTape x))) : PairNull E := by
  intro b
  obtain ⟨U,k,w⟩ := p b
  have o : OpenEvent (joined (OpenAt U b)) := by
    refine ⟨fun x y => openR _ _ (x.join y),?_⟩
    intro x y z
    obtain ⟨n,h⟩ := openO U b _ z
    exact ⟨n,fun _ _ a t => h _ ((join_agree a t).mono (leP _ _))⟩
  refine ⟨_,o,fun x y t => w (join x y) (by
    change E (evenTape (join x y)) (oddTape (join x y))
    rw [(unpair _ _).1,(unpair _ _).2]
    exact t),?_⟩
  let F := fun i => dual (joined (stage U b (ev i)))
  have d : ChoiceDef M F := fun i x => stageD (RV.const _) (Num.const _) (i.add i)
    ((laneD (Num.const 0) x).join (laneD (Num.const 1) x))
  have a : nested F := fun t _ p => stage_mono (ll (monoL _ t) (monoR _ t)) _ p
  have j (i) : Thin (F i) b :=
    joined_price (n:=i) (stageR U b _) (stageL U b _) ⟨U,k,fun _ => stage_open _⟩
  apply (union_price d a _ j).sub
  · intro x h
    obtain ⟨i,p⟩ := (covered _ _ _).mp h
    exact ⟨i,stage_mono (leP _ _) _ p⟩
  intro i
  exact fun x h => (show Overt (dual (joined (stage U b (ev i)))) from by
    obtain ⟨c,v⟩ := widthCoins i
    obtain ⟨g⟩ := has_grid (M:=M) 1 (pow i)
    have u : PairLocal c.width c.width (joined (stage U b (ev i))) := by
      rw [v]
      exact fun _ _ _ _ x y => stageL _ _ _ _ _ (join_agree x y)
    exact (observe_reads g u).localE.overt) x h

end FirstJump.Internal.Estimates
