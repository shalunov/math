import IU881Obstacle
import K852Quantiles
import K852Fair

/-! Move the subset-word injections of IU881.Fair to the numerical
cover formalism. Delay each mark until the budget index. All levels,
lengths, finite counts and injections belong to the model. -/
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace IU862.Client
open IU881.Shift IU881.Freeze
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3200000
set_option maxRecDepth 5200

def Admitted (O : M.obj) (k t : N M) :=
  k ≤ lo t ∧ IU881.seen M O (decode (lo t) t) (lo t)

theorem admission_code (O : M.obj) :
    ∃ B : Real M, ∀ k t, Mark B k t ↔ Admitted O k t := by
  let n := Num.norm (V.root M)
  exact mark_set (Admitted O) ((n.lo.le n.hi.lo).and
    (IU881.seenD (V.const O) (decodeV n.hi.lo n.hi) n.hi.lo))

theorem seen_at_level {O : M.obj} {B : Real M} {k n w : N M}
    (marks : ∀ t, Mark B k t ↔ Admitted O k t) (h : Hit B k n w) :
    k ≤ n ∧ IU881.seen M O (decode n w) n := by
  obtain ⟨x,rfl,t,l,a,c⟩ := h
  obtain ⟨r,s⟩ := (marks _).mp a
  have e : same (lo t) (decode (lo t) t) x.v := by
    intro i hi
    rw [decode_mem,and_iff_right (show M.mem i.v (lo t).v from hi),asN_v,is_bit,c _ hi]
  exact ⟨ll r l,seen_carry (e.chain ((decode_same x n).rev.mono l)) l (decode_sub _ _) s⟩

theorem admission_bound {O : M.obj} {B : Real M} {k : N M}
    (marks : ∀ t, Mark B k t ↔ Admitted O k t) (u : IU881.budget M O k) :
    Bound B k := by
  apply (bound_iff B k).mpr
  intro n
  by_cases a : k ≤ n
  · obtain ⟨m,rfl⟩ := apart a
    obtain ⟨f,e,i⟩ := u m
    let q := fun w => IU881.Freeze.word m (read M f (decode (plus k m) w))
    have iq : Inside q := graph_exists
      (wordN (Num.const _) ((V.const f).rd (decodeV (Num.const _) (Num.norm (V.root M)))))
    have b : charge B k (plus k m) ≤ pow m := by
      apply (hit_count B k (plus k m)).le (level_count m) iq
      · intro w _
        exact ⟨view M (read M f (decode (plus k m) w)),rfl⟩
      intro v w hv hw r
      have sv := (seen_at_level marks hv).2
      have sw := (seen_at_level marks hw).2
      exact decode_inj (hit_level hv) (hit_level hw)
        (i _ _ sv sw (word_unique (e _ sv) (e _ sw) r).2)
    have t := stretch_mono k b
    unfold pow at t ⊢
    rwa [← stretch_assoc,comm m k] at t
  have no : ∀ w, ¬ Hit B k n w := fun _ h => a (seen_at_level marks h).1
  rw [charge,(Card.zero no).value,zero_stretch]
  exact zle _

theorem thin_of_fair {P : Real M → Prop} (p : IU881.Fair M P)
    (k : N M) : Thin (fun x => ¬ P x) k := by
  obtain ⟨O,u,h⟩ := p k
  obtain ⟨B,b⟩ := admission_code O
  refine ⟨B,admission_bound (b k) u,fun x hx => ?_⟩
  obtain ⟨i,s⟩ := h x hx
  let n := plus k i
  refine ⟨Cyl x n,(b _ _).mpr ?_,own x n⟩
  unfold Admitted
  rw [Cyl,lo_tab]
  exact ⟨leP _ _,decode_sub _ _,i,leQ _ _,((decode_same x n).rev.mono (leQ _ _)).carry s⟩

/-- One actual Borel null set, for the very same fair probability used
in the representation equation. The event itself need not be Borel. -/
theorem null_of_fair {coin : M.obj} (ad : AD M) (c : IU851.Fair M coin)
    {P : Real M → Prop} (d : Region M P) (p : IU881.Fair M P) :
    ∃ Z, IU851.Borel M Z ∧ read M coin Z = M.empty ∧
      ∀ x : Real M, ¬ M.mem x.v Z → P x := by
  obtain ⟨B,b,h⟩ := IU852FO.null_code (P:=fun x => ¬ P x) ad
    (fun v => (d v).neg) (thin_of_fair p)
  obtain ⟨a,z⟩ := IU852FO.small_null c b
  refine ⟨_,a,z,fun x hx => byContradiction fun e => hx ?_⟩
  exact (IU852FO.mem_real (P:=AllOpen B) (fun v => allOpenD (RV.const _) v) x).mpr (h x e)

end IU862.Client
end
