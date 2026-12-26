import IU221Descent
open IU16410 IU823FO IU821FO IU222FO
noncomputable section
namespace IU221FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
variable {Γ : Type u} {A : Ctx M Γ}
variable {f g : Γ → M.obj} {i j k : Γ → N M} {x y : Γ → Real M}
variable {I e a Y F H : M.obj}


variable {P : N M → Real M → Prop} {U : Real M} {n b : N M}
def AntitoneR (P : N M → Real M → Prop) := ∀ i j, i ≤ j → ∀ x, P j x → P i x
def Live (P : N M → Real M → Prop) (w : N M) :=
  ∀ i, ∃ x : Real M, InCyl x w ∧ P i x

theorem liveD (d : ChoiceDef M P) : LocalPred M (Live P) := by
  intro Γ A i u
  apply D.allN; apply D.exR
  let t := RV.view (V.last A.up)
  exact (inCylD t u.up.up).and (d (Num.norm (V.last A)).up t)

theorem bit_cases (x : Real M) (i : N M) : bit x i = 0 ∨ bit x i = 1 := by
  unfold bit; split <;> simp

theorem live_next (anti : AntitoneR P) {w : N M} (h : Live P w) :
    ∃ t, Ext w t ∧ Live P t := by
  let B (z : N M) := ∀ i, ∃ x : Real M, InCyl x w ∧ P i x ∧ bit x (lo w) = z
  have e : ∃ z, B z := by
    by_cases b : B 0
    · exact ⟨_,b⟩
    obtain ⟨k,hk⟩ := not_forall.mp b
    refine ⟨1,fun i => ?_⟩
    obtain ⟨x,hx,p⟩ := h (plus k i)
    refine ⟨x,hx,anti _ _ (leQ _ _) x p,(bit_cases _ _).resolve_left ?_⟩
    exact fun l => hk ⟨x,hx,anti _ _ (leP _ _) x p,l⟩
  obtain ⟨z,hz⟩ := e
  obtain ⟨x,hx,_,p⟩ := hz 0
  refine ⟨_,ext_cyl hx (next _),fun i => ?_⟩
  obtain ⟨y,hy,r,g⟩ := hz i
  refine ⟨y,(own _ _).transfer ?_,r⟩
  rw [Cyl,lo_tab]
  intro j hj
  rcases ltS.mp hj with rfl|l
  · exact p.trans g.symm
  exact hx.same hy _ l

theorem nested (d : ChoiceDef M P) (anti : AntitoneR P) (l : ∀ i, Local i (P i))
    (h : ∀ i, ∃ x, P i x) : ∃ x, ∀ i, P i x := by
  have t : Live P 0 := by
    intro i
    obtain ⟨x,r⟩ := h i
    exact ⟨x,fun j e => (lt0 _ (lo_zero ▸ e)).elim,r⟩
  obtain ⟨c,hc,_,g⟩ := branch (liveD d)
    (T:=fun _ w v => Ext w v ∧ Live P v)
    (fun _ a b => (extD a b).and (liveD d b)) t
    (fun _ _ => live_next anti) (fun _ _ _ e => e.2)
  obtain ⟨x,hx⟩ := fusion hc (fun i => (g i).1)
  have q : Inside (fun i => lo (c i)) :=
    graph_exists (((FnV.fixed hc).call (Num.norm (V.root _))).lo)
  refine ⟨x,fun i => ?_⟩
  obtain ⟨y,hy,p⟩ := (g i).2 i
  exact l i _ _ ((hy.same (hx _)).mono (ll (.inr (next _)) (rising q (fun j => (g j).1.1) _))) p

theorem thin_of_size {Q : Real M → Prop} (p : Region M Q) (l : Local n Q)
    (s : stretch (size Q n) b ≤ pow n) : Thin Q b := by
  obtain ⟨t,h⟩ := exact_mask p n
  exact ⟨_,h.legal p l s, fun a r => (finiteOpen_eq t b a).mpr ((h.bans l a).mpr r)⟩

theorem size_all (n : N M) : size (fun _ : Real M => True) n = pow n := by
  apply Card.value
  have e : slice (fun _ : Real M => True) n = Level n := by
    funext w
    simp [slice,Level]
  rw [e]
  exact level_count _

theorem full_escape {U : Real M} (h : Bound U 1) : ∃ x, ¬ OpenAt U 1 x := by
  obtain ⟨x,hx⟩ := nested (P:=fun n x => ¬stage U 1 n x)
    (fun n x => (stageD (RV.const _) (Num.const _) n x).neg)
    (fun _ _ e a t r => t (stage_mono e a r)) (fun n => (stageL _ _ _).neg) (by
      intro n
      apply Classical.byContradiction
      intro hn
      have le : pow n ≤ charge U 1 n :=
        (level_count n).subset (hit_count _ _ _) (by
          rintro _ ⟨a,rfl⟩
          exact ⟨a,rfl,not_not.mp (fun t => hn ⟨a,t⟩)⟩)
      have bad := ll (stretch_mono 1 le) ((bound_iff _ _).mp h n)
      rw [show (1:N M) = S 0 from rfl,stretch_s,stretch_zero] at bad
      have ne := strictR (pow n) (pow_pos n)
      rw [p0] at ne
      exact nlt bad ne)
  exact ⟨x,fun v => ((covered _ _ _).mp v).elim (fun n t => hx n t)⟩

theorem positive_lists (ad : AD M) (p : Partition M Y) (f : Into M I Y F) (e a : M.obj) :
    ∃ (W C : Real M) (b : N M), Large W b ∧ ∀ x, ¬OpenAt W 0 x →
      ∃ w, Complete w (cell I e a F x) ∧ ∀ i, bit w i = 1 ↔ OpenAt C i x := by
  obtain ⟨R,t⟩ := table_exists p f e a
  have empty : Large (finiteOpen 0 : Real M) 1 := by
    intro E h
    obtain ⟨x,hx⟩ := full_escape h
    exact ⟨x,fun r => ((finiteOpen_eq _ _ _).mp r).elim
      (fun w v => empty_mask w v.1),hx⟩
  obtain ⟨W,u,⟨C,b⟩,_⟩ := positive_piece ad t.2.1 empty
  refine ⟨W,C,_,u,fun x hx => ?_⟩
  obtain ⟨w,g,c⟩ := b x hx
  exact ⟨w,(t.2.2 _ _).mp g,c⟩

end IU221FO
