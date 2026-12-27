import IU11121Continuity
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}
variable {D E F K M L : N V} {l h o z : V.obj}

open IU11121.Forcing (Intersection intersection cap_event)
variable (P : Data V j x b c f g)

def Clean (V : ZFCModel.{0}) (b g e : V.obj) :=
  V.mem e b ∧ ∀ t a d, V.mem t b → Intersection V.toSets t e a → Diff V.toSets t e d →
    Add V.toSets (V.app g a) (V.app g d) (V.app g t)

def Test (V : ZFCModel.{0}) (b g e : V.obj) :=
  ∀ t a d u v w, V.mem t b → Intersection V.toSets t e a → Diff V.toSets t e d →
    V.atPair g a u → V.atPair g d v → V.atPair g t w → Add V.toSets u v w

theorem dAdd (V : ZFCModel.{0}) (a d t : Nat) :
    V.D (fun z => Add V.toSets (z a) (z d) (z t)) := by
  unfold Add PosRat RatSum RatLT Ratio
  cellCode V <;> exact 0

theorem dTest (V : ZFCModel.{0}) (b g e : Nat) :
    V.D (fun z => Test V (z b) (z g) (z e)) := by
  unfold Test Intersection Diff
  repeat' first | apply dAdd | apply D.atom | apply D.atPair | apply D.both | apply D.neg |
    apply D.iff | apply D.imp | apply D.every

theorem pieces_union (i : Intersection V.toSets t e a) (u : Diff V.toSets t e d) :
    UnionOf V.toSets a d t := by intro z; rw [i,u]; tauto

include P

theorem Data.test_iff (he : V.mem e b) : Test V b g e ↔ Clean V b g e := by
  obtain ⟨_,m⟩ := P.ext.1
  constructor
  · intro test
    refine ⟨he,?_⟩
    intro t a d ht i u
    exact test t a d _ _ _ ht i u (m.2 _ (P.cap ht he i)).2 (m.2 _ (P.diff ht he u)).2 (m.2 _ ht).2
  · intro h t a d u v w ht i s au dv tw
    rw [← map_at m au,← map_at m dv,← map_at m tw]
    exact h.2 _ _ _ ht i s

theorem Data.test_family : ∃ l, ∀ e, V.mem e l ↔ Clean V b g e := by
  obtain ⟨l,h⟩ := V.cut b (push b (V.env g)) (fun z => Test V (z 1) (z 2) (z 0)) (dTest V 1 2 0)
  refine ⟨l,fun e => (h e).trans ?_⟩
  exact ⟨fun r => (P.test_iff r.1).mp r.2,fun r => ⟨r.1,(P.test_iff r.1).mpr r⟩⟩

theorem Data.clean_of (he : V.mem e b) (k : N V)
    (lower : ∀ t a d, V.mem t b → Intersection V.toSets t e a → Diff V.toSets t e d →
      ∀ m, 0 < m → cost V g a m + cost V g d m ≤ cost V g t m + k) : Clean V b g e := by
  refine ⟨he,?_⟩
  intro t a d ht i u
  have ha := P.cap ht he i
  have hd := P.diff ht he u
  exact grid_sum (P.cut ha) (P.cut hd) (P.cut ht) k (allowance V)
    (lower t a d ht i u) (fun _ hm => P.union_bound ha hd (pieces_union (V := V) i u) hm)

theorem Data.clean_bound (ce : Clean V b g e) (ht : V.mem t b) (ha : V.mem a b) (hd : V.mem d b)
    (ae : V.sub a e) (de : Disjoint V.toSets d e) (at' : V.sub a t) (dt : V.sub d t) (hm : 0 < M) :
    cost V g a M + cost V g d M ≤ cost V g t M + 1 := by
  obtain ⟨u,i⟩ := intersection V.laws t e
  obtain ⟨v,s⟩ := difference V.laws t e
  have hu := P.cap ht ce.1 i
  have hv := P.diff ht ce.1 s
  have au := P.cm ha hu (fun z h => (i z).mpr ⟨at' z h,ae z h⟩) hm
  have dv := P.cm hd hv (fun z h => (s z).mpr ⟨dt z h,de z h⟩) hm
  exact (add_le_add au dv).trans
    (sum_grid (P.cut hu) (P.cut hv) (P.cut ht) (ce.2 t u v ht i s) hm).1

end
end IU11121.ProductSpace

