import IU8101CategoryHead

open IU16410 IU823FO IU8111 Classical
noncomputable section
namespace IU8101.FO
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3200000
set_option maxRecDepth 6000


namespace ProductSpace.Only
variable {B : ProductSpace M} {i : N M} {E : M.obj}

theorem small_inverse (u : B.Only i) (p : B.Valid) {P : M.obj → Prop}
    (t : B.Small (fun z => P (read M z i.v))) :
    FactorSmall M (read M B.X i.v) (read M B.Dm i.v) P := by
  obtain ⟨G,_,k,g⟩ := (small_cover p).mp t
  obtain ⟨_,q⟩ := p.2
  let Y := read M B.X i.v
  let F := fun j => Chart.part M Y (fun x => M.mem (B.single x) (read M G j))
  have d : V (base M) F := by
    unfold F Chart.part
    apply V.pick (V.const _)
    repeat' first | with_reducible apply singleV | fo2
  obtain ⟨a,v⟩ := tab_spec M.omega d
  have l (j : N M) (x) (hx : M.mem x Y) :
      M.mem x (read M (tab M M.omega F) j.v) ↔ M.mem (B.single x) (read M G j.v) := by
    rw [v _ j.ok]
    exact (Chart.part_spec ((B.singleV (V.root M)).mem (V.const _)) x).trans (and_iff_right hx)
  refine ⟨_,a,fun j x hx n => ?_,fun x hx r => ?_⟩
  · let m := plus (S i) n
    obtain ⟨a,_,e⟩ := (p.near_open (u.make hx) m).basis p (u.make hx) (p.diag (u.make hx) m)
    obtain ⟨b,hb,w⟩ := (k j).2.2 a
    refine ⟨_,coord (p.point b) u.at_index,S (lo b),fun z hz h => ?_⟩
    have c : B.Ball b (B.single z) := u.near (by rw [B.single_read _ _ u.at_index]; exact h)
    have f := e _ (u.make hz) (hb _ (u.make hz) c) i u.at_index (Sle.mp (leP _ _))
    rw [B.single_read _ _ u.at_index,B.single_read _ _ u.at_index] at f
    exact ⟨(q.atCoord i).dist.antitone hx hz (leQ _ _) f,
      fun s => w _ (u.make hz) c ((l j z hz).mp s)⟩
  obtain ⟨j,b⟩ := g _ (u.make hx) (by rw [B.single_read _ _ u.at_index]; exact r)
  exact ⟨j,(l j _ hx).mpr b⟩

theorem to_factor (u : B.Only i) (p : B.Valid) (f : Family M B.X E) (t : B.Ergodic E) :
    FactorErgodic M (read M B.X i.v) (read M B.Dm i.v) (read M E i.v) := by
  intro U _ b v
  let D := product M B.X B.Dm B.I
  let g : Chart.Continuous D (factor M (read M B.X i.v) (read M B.Dm i.v)) :=
    ⟨fun z => ⟨_,coord z.property u.at_index⟩,fun z => read M z i.v,
      fun z => z.rd (V.const _),fun _ => rfl,fun _ n => ⟨n,fun _ w => w i u.at_index⟩⟩
  let P := fun z => M.mem (read M z i.v) U
  have l := test_of_borel (C:=D) (P:=P) (((V.root M).rd (V.const i.v)).mem (V.const U)) (g.preimage b)
  have e (x) (hx : M.mem x B.Y) : M.mem x (cut D P) ↔ P x := cut_iff D l.1 ⟨x,hx⟩
  have h := t (cut D P) (fun S σ => ⟨_,l.2 S σ,fun _ => Iff.rfl⟩) (by
    intro x y hx hy r
    rw [e x hx,e y hy]
    exact v _ _ (coord hx u.at_index) (coord hy u.at_index) ((q_eq f p.1 hx hy).mp r _ u.at_index))
  exact h.imp (fun z => u.small_inverse p ((Small.congr e).mp z))
    (fun z => u.small_inverse p ((Small.congr (fun x hx => not_congr (e x hx))).mp z))
end ProductSpace.Only
namespace Category
variable {X Dm C R E W O U L x y z t : M.obj} {h n m : N M}
open ProductSpace

def one (i : N M) := Chart.part M M.omega (fun j => j = i.v)
theorem one_iff (i : N M) (j) : M.mem j (one i) ↔ j = i.v := by
  rw [one,Chart.part_spec ((V.root M).eq (V.const i.v))]
  exact ⟨And.right,fun h => ⟨h.symm ▸ i.ok,h⟩⟩

theorem oneV {i : Γ → N M} (n : Num A i) : V A (fun z => one (i z)) := by
  unfold one Chart.part
  apply V.pick (V.const _)
  fd
theorem one_sub (i : N M) : M.sub (one i) (initial M (S i).v) := by
  intro j h
  rw [(one_iff i j).mp h]
  exact (mem_prefix _ _ _).mpr ⟨i.ok,next i⟩
theorem one_omega (i : N M) : M.sub (one i) M.omega :=
  fun _ h => prefix_sub _ _ (one_sub i _ h)
abbrev unitSpace (X Dm C : M.obj) (i : N M) := space M X Dm C (one i)
theorem only_at (X Dm C : M.obj) (i : N M) : (unitSpace X Dm C i).Only i := one_iff i
theorem unit_valid (p : Codes M X Dm C R) (i : N M) : (unitSpace X Dm C i).Valid :=
  ⟨one_omega i,R,p⟩
end Category
end IU8101.FO
