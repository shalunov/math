import MartinLR.Recovery.Projection
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

open RR.Internal.Reading RR.Internal.Listing.Lottery.Shift

theorem small_left (h : Thin (fun r => ¬OpenAt U 0 r) k) :
    ∃ n, stretch (size (leftIn U n) n) k ≤ pow n := by
  obtain ⟨B,c,e⟩ := h
  let G := fun n r => stage U 0 n r ∨ stage B k n r
  have dd : ChoiceDef M G := fun n r =>
    (stageD (RV.const _) (Num.const _) n r).or (stageD (RV.const _) (Num.const _) n r)
  have l (n) : Local n (G n) := fun _ _ a v =>
    v.imp (stageL _ _ _ _ _ a) (stageL _ _ _ _ _ a)
  have g (s n) (a : s ≤ n) (r) (v : G s r) : G n r :=
    v.imp (stage_mono a _) (stage_mono a _)
  have j (r) : ∃ n, G n r := by
    by_cases v : OpenAt U 0 r
    · obtain ⟨n,f⟩ := (covered ..).mp v
      exact ⟨n,.inl f⟩
    obtain ⟨n,f⟩ := (covered ..).mp (e r v)
    exact ⟨n,.inr f⟩
  obtain ⟨n,t⟩ := bounded_stage dd l g j
  exact ⟨n,clopen_price (leftR _ _) (leftL _ _)
    ⟨B,c,fun r v => stage_open _ ((t r).resolve_left v)⟩⟩

theorem left_count (d : TLe U x) (q : Normal U) :
    Computes (bit x) (fun n => size (leftIn U n) n) := by
  apply countLevelPC (T:=fun n => slice (leftIn U n) n) _ ident
  · exact fun _ _ e => ((slice_iff (leftL _ _) _).mp e).1
  exact ((levelPC ident.left ident.right).both
    (q.check d (kon 0) ident.left ident.right).neg).congr fun _ => (slice_iff (leftL _ _) _).symm

/-- A relatively effectively closed set hit by a random tape is positive.
The stage search uses no modulus from the ambient model. -/
theorem random_positive (p : EffectivelyClosed x P) (v : P m) (h : MartinLof x m) :
    Positive P := by
  obtain ⟨U,d,q,e⟩ := present_closed p
  apply Classical.byContradiction
  intro b
  let A := fun j n => stretch (size (leftIn U n) n) (S j) ≤ pow n
  have c : Check (bit x) (fun i => A (lo i) (hi i)) :=
    Check.le (shiftPC ((left_count d q).ap ident.right) ident.left.succ)
      (shiftPC (kon 1) ident.right)
  have a (j) : ∃ n, A j n := by
    have t : Thin P (S j) := not_not.mp fun z => b ⟨_,z⟩
    exact small_left (t.sub fun _ w => (e _).mpr w)
  obtain ⟨g,u,y⟩ := choose_check (P:=A) c a
  let T := fun j n r => g j ≤ n ∧ leftIn U (g j) r
  have l (j n) : Local n (T j n) := fun _ _ z k =>
    ⟨k.1,leftL _ _ _ _ (z.mono k.1) k.2⟩
  have t : Stages x T :=
    ⟨l,fun _ _ _ e _ w => ⟨ll w.1 e,w.2⟩,
      (Check.le (u.ap ident.left) ident.right.left).both
        (q.check d (kon 0) (u.ap ident.left) ident.right.right).neg⟩
  have paid (j n) : stretch (size (T j n) n) (S j) ≤ pow n := by
    have r : Region M (T j n) := fun z =>
      ((Num.const _).le (Num.const _)).and (leftR _ _ z)
    exact clopen_price r (l j n) ((clopen_thin (leftR _ _) (leftL _ _) (y j)).sub
      (fun _ s => s.2))
  obtain ⟨j,s⟩ := t.pass paid h
  exact s (g j) ⟨refl _,fun z => (e _).mp v (stage_open _ z)⟩

/-- Hidden compact pieces must have uniformly enumerated complements. -/
theorem hidden_piece (h : MartinLof x (join m t)) (d : TLe U x)
    (b : Budget U) {K : N M → Real M → Prop} (e : ∀ j z, K j z ↔ ¬OpenAt U j z) :
    ∃ j, K j t ∧ EffectivelyClosed x (K j) := by
  obtain ⟨f,l,q⟩ := uniform_of_le d
  obtain ⟨j,s⟩ := (vanLambalgen_rev.mp h).1 _ _ l q b
  obtain ⟨B,l,q,a⟩ := (uniform_of_le d).normalize
  refine ⟨j,(e _ _).mpr s,ec_closedCode.mpr ⟨fun w => ¬Mark B j w,?_,?_⟩⟩
  · exact (Check.eq (Computes.ap l ((kon j).pair ident)) (kon 1)).neg.congr
      fun _ => not_congr bit_one
  intro r
  rw [e,← a,covered]
  exact ⟨fun h n z => h ⟨n,(q _ _ _).mpr z⟩,fun h ⟨n,z⟩ => h n ((q _ _ _).mp z)⟩

end MartinLR.Recovery
