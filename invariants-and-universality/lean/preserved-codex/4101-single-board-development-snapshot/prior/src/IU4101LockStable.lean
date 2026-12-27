import IU4101LockFixed
open IU4101LookupBank IU4101UniformRawLeaf IU4101RenderedObservation IU4101MovedCoordinate
open IU4101SafeRungCutoff IU4101WholeRosterCutoff IU4101ExtractOldPaths IU4101LimitMarkerDigits
open IU4101BottomBoard
open IU4101DistinctRows IU4101ProjectedRoster IU4101ContinuationRoster IU4101LateSlotsFresh
open IU4101RungSpacing IU4101DistinctOldMatches IU4101CanonicalRawPoint IU4101LookupPoolAlignment
open IU4101RawCoordinates IU4101SelectedTail IU4101FreeSlotAction IU4101PhysicalChildFiber
open IU4101FreeFreshMatch IU4101PhysicalConeAction
open IU4101LimitFreshSlot IU4101CanonicalLimitPacket IU4101PathPrefixTransport IU4101CanonicalPaths
open IU4101CanonicalLimitRoster
open IU16410 IU823FO IU4101ADRecoding IU4101ChartLift IU4101PhysicalTopology IU4101RawPayload
open IU4101ActualRankQueries IU4101OrdinalAlphabet IU4101PhysicalEdgeRows IU4101LimitActualPath
open IU4101ConeSupport IU4101LimitLocation IU4101FrozenAncestors IU4101PhysicalFreeze IU4101TypedGuardTests
open IU4101TwoSortStage IU4101NumericBorel IU4101OrderedNumericWords IU4101DepthSort
open IU4101DemandCoordinates IU4101SortedDemandClosure IU4101ContinuationDenseLean
open IU4101SignedDemandRoster IU4101CoreRequestSequence IU4101SingleMatching
open IU4101SingleTreeDock IU4101TemporaryTreeCompletion IU4101MatchingCertificate
open IU4101FreezeRoster IU4101ClosedPathFreeze IU4101FiniteTreeExtension IU4101FiniteBasis
open IU4101ClosedShapeCode IU4101SignedBasis IU4101Fusion IU4102.Native Classical
noncomputable section
namespace IU4101Lock
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
attribute [local instance] IU4101Fusion.instMem
set_option maxHeartbeats 50000000
set_option maxRecDepth 17500

variable {P : RawPlan M} {L W U x y : M.obj} {w p q : N M}

variable {r k l n j : N M} (s : Setting M) (h : Batch M) {D₀ d v : M.obj}

theorem fix_equiv (act : TreeAction M.omega P.a L W U)
    (h : Fixes P U w) (a : lo p = lo w) (b : lo q = lo w)
    (m : IU4102.rel U (rank P.I (lo p)) (hi p).v (hi q).v) : p = w ↔ q = w := by
  rw [a] at m
  have combine (i : N M) (l : lo i = lo w) (e : (hi i).v = (hi w).v) : i = w := by
    have z := N.ext e
    calc
      i = cp (lo i) (hi i) := (IU4101DenseMixed.pair_split i).symm
      _ = w := by rw [l,z,IU4101DenseMixed.pair_split]
  constructor
  · rintro rfl
    exact combine q b (act.single m h)
  · rintro rfl
    exact combine p a (act.distinct m h)

def Prefix (P : RawPlan M) (r k : N M) (x z : M.obj) (n : N M) :=
  ∀ j : N M, j ≤ n → read M (rawPath (rank P.I r) x k) j.v = read M (rawPath (rank P.I r) z k) j.v

theorem fixed_prefix {z : M.obj} (hx : M.mem x s.P.X) (hy : M.mem y s.P.X) (hz : M.mem z s.P.X)
    (ar : active s.P r) (li : IU4102.lim (rank s.P.I r)) (act : TreeAction M.omega s.P.a s.L s.W U)
    (mv : MovedDiagram M.omega s.P.a s.L s.W U x y) (fixed : IU4102.rel U (rank s.P.I r) k.v k.v)
    (h : Fixes s.P U (slot s.P s.L s.W r (rawPath (rank s.P.I r) z k) n)) :
    Prefix s.P r k x z n ↔ Prefix s.P r k y z n := by
  obtain ⟨f,g,p,q,df,dg,fp,gq,cell⟩ := moved_entry_actual act hx hy mv fixed
  have gx := (s.P.raw _).mp hx
  have gy := (s.P.raw _).mp hy
  have path : MovedPath M.omega s.L s.W U (rank s.P.I r)
      (rawPath (rank s.P.I r) x k) (rawPath (rank s.P.I r) y k) := by
    unfold rawPath
    rw [read_old gx.family df,read_old (gx.roster df) fp,read_old gy.family dg,read_old (gy.roster dg) gq]
    rcases cell with zz|⟨i,pr,_⟩|m
    · exact (li.1 zz.1).elim
    · exact (li.2 ⟨i,pr⟩).elim
    · exact m.2
  have fx := raw_limit_maps hx ar li k
  have fy := raw_limit_maps hy ar li k
  have fz := raw_limit_maps hz ar li k
  unfold Prefix
  rw [← slot_iff_prefix_digits s.trees ar li fx fz n,← slot_iff_prefix_digits s.trees ar li fy fz n]
  exact fix_equiv act h (by simp only [slot,lo_cp]) (by simp only [slot,lo_cp])
    (slot_moves s.trees act ar li fx path n)

theorem limit_bit (hx : M.mem x s.P.X) (ar : active s.P r)
    (li : IU4102.lim (rank s.P.I r)) (k n m : N M) :
    RawTest x (rank s.P.I r) k.v n.v m.v ↔ read M (rawPath (rank s.P.I r) x k) n.v = m.v := by
  simpa only [IU4101LimitDigitBorel.digit,lo_cp,hi_cp] using
    IU4101LimitDigitBorel.exact_raw_limit_test s.P (active_mem ar) li hx (cp (cp k n) m)

theorem next_prefix (a : Actual s h D₀) (loc : Local (contextOf s h)) (hd : M.mem d s.P.X)
    (ar : active s.P r) (li : IU4102.lim (rank s.P.I r))
    (old : n ≠ 0 → Near (contextOf s h) d (fun x => Prefix s.P r k x (read M h.F d) (pred n))) :
    Near (contextOf s h) d (fun x => Prefix s.P r k x (read M h.F d) n) := by
  let z := read M h.F d
  have hz : M.mem z s.P.X := (IU4103.typed a.graph (legal_read_old a.graph hd)).2
  let anchor := rawPath (rank s.P.I r) z k
  let o := fun j => slot s.P s.L s.W r anchor j
  have live := active_slot s.trees ar li anchor
  let m := (⟨read M anchor n.v,(IU4103.typed (raw_limit_maps hz ar li k)
    (legal_read_old (raw_limit_maps hz ar li k) n.ok)).2⟩ : N M)
  obtain ⟨U,b,act,fx,fn,fp,word,see,run⟩ := known_read s h a loc hd ar (live n) (live (pred n)) k n m
  obtain ⟨y,hy,mv,trueBit⟩ := run d hd see
  have first : Prefix s.P r k y z n := (fixed_prefix s hz hy hz ar li act mv fx fn).mp (fun _ _ => rfl)
  have good := trueBit.mp ((limit_bit s hy ar li k n m).mpr (first n (.inl rfl)))
  have earlier : Near (contextOf s h) d (fun x => n ≠ 0 → Prefix s.P r k x z (pred n)) := by
    by_cases e : n = 0
    · exact near_true _ s.basis hd (fun _ ne => (ne e).elim)
    exact near_map _ (old e) (fun _ hit _ => hit)
  obtain ⟨v,sv,check⟩ := earlier
  refine ⟨join v word,(join_seen _ s.basis _ _ _).mpr ⟨sv,see⟩,?_⟩
  intro t ht hsee
  obtain ⟨u,w⟩ := (join_seen _ s.basis _ _ _).mp hsee
  have hx := (IU4103.typed a.graph (legal_read_old a.graph ht)).2
  obtain ⟨y',hy',mv',test⟩ := run t ht w
  apply (fixed_prefix s hx hy' hz ar li act mv' fx fn).mpr
  rintro j (rfl|lt)
  · exact (limit_bit s hy' ar li k j m).mp (test.mpr good)
  · have ne : n ≠ 0 := fun e => lt0 j (e ▸ lt)
    have prior := (fixed_prefix s hx hy' hz ar li act mv' fx fp).mp (check t ht u ne)
    apply prior j
    obtain ⟨l,el⟩ := (casesN n).resolve_left ne
    rw [el,pred_s]
    exact ltS.mp (el ▸ lt)

end IU4101Lock
