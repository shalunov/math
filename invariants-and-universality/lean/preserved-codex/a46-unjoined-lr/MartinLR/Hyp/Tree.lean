import MartinLR.Hyp.Lex
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Hyp
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {s f : Fn M} {x y b g r : Real M} {n m i j k e t u v w : N M}
variable {X Y : Γ → Real M} {I J K : Γ → N M} {F : Γ → Fn M}

variable {P : N M → Prop}

def Greedy (P : N M → Prop) (w : N M) :=
  (∃ r, P r ∧ Pre w r) ∧ ∀ r x, P r → P x → Pre w r → KB x r → Pre w x

theorem greedyD (d : LocalPred M P) : LocalPred M (Greedy P) := by
  intro Γ A I w
  let r := Num.norm (V.last A)
  let x := Num.norm (V.last A.up)
  apply D.and
  · apply D.exN; exact (d r).and (D.pre w.up r)
  apply D.allN; apply D.allN
  exact (d r.up).imp ((d x).imp ((D.pre w.up.up r.up).imp
    ((kbD x r.up).imp (D.pre w.up.up x))))

theorem extends_iff : Pre (extend w i) v ↔ Pre w v ∧ lo w < lo v ∧ look v (lo w) = i := by
  constructor
  · intro a
    have b := a.1
    rw [ext_len,Sle] at b
    refine ⟨(ext_pre _ _).trans a,b,?_⟩
    rw [← a.2 _ (by rw [ext_len];exact next _),ext_last]
  rintro ⟨a,b,rfl⟩
  refine ⟨by rw [ext_len,Sle];exact b,fun j h => ?_⟩
  rw [ext_len,ltS] at h
  rcases h with rfl|h
  · exact ext_last _ _
  exact ((ext_pre _ _).2 _ h).symm.trans (a.2 _ h)

theorem matches_pre (a : Pre w u) (b : Pre w v) : matchesAt u v (lo w) :=
  fun _ h => (letters a h).symm.trans (letters b h)

theorem kb_asymm (l : KB v w) (r : KB w v) : False := kb_ir _ (kb_trans l r)

theorem greedy_step (d : LocalPred M P) (g : Greedy P w)
    (noMin : ∀ r, P r → ∃ x, P x ∧ KB x r) : ∃ i, Greedy P (extend w i) := by
  have h : ∃ r, P r ∧ Pre w r ∧ lo w < lo r := by
    apply Classical.byContradiction
    intro t
    have bound {r : N M} (p : P r) (a : Pre w r) : lo r ≤ lo w :=
      (total _ _).resolve_right (fun b => t ⟨r,p,a,b⟩)
    let R := fun r => P r ∧ Pre w r
    let r := minim R
    have hr := min_spec (P:=R) (fun i => (d i).and (D.pre (Num.const _) i)) g.1
    obtain ⟨x,p,l⟩ := noMin r hr.1.1
    have a := g.2 r x hr.1.1 p hr.1.2 l
    rcases l with ⟨i,m,q⟩|⟨_,l⟩
    · have b := tll (letter_pos q.1) (bound p a)
      have e := matches_pre a hr.1.2 _ b
      rw [e] at q
      exact prior_ir _ q
    exact hr.2 _ l ⟨p,a⟩
  let R := fun i => ∃ r, P r ∧ Pre (extend w i) r
  have dd : LocalPred M R := by
    intro Γ A I i
    apply D.exN
    let r := Num.norm (V.last A)
    exact (d r).and (D.pre (extendD (Num.const _) i.up) r)
  obtain ⟨v,p,a,l⟩ := h
  let i := minim R
  have t := min_spec (P:=R) dd ⟨_,v,p,extends_iff.mpr ⟨a,l,rfl⟩⟩
  refine ⟨i,t.1,fun r x pr px e k => ?_⟩
  obtain ⟨ar,br,cr⟩ := extends_iff.mp e
  have ax := g.2 r x pr px ar k
  have m := matches_pre ar ax
  have bx : lo w < lo x := (split_lt _ _).resolve_right fun b =>
    kb_asymm k (.inl ⟨_,m,by rw [eq_letter br];exact sn _,.inl (letter_end b)⟩)
  refine extends_iff.mpr ⟨ax,bx,?_⟩
  rcases total (look x (lo w)) i with (h|h)|h
  · exact h
  · exact (t.2 _ h ⟨x,px,extends_iff.mpr ⟨ax,bx,rfl⟩⟩).elim
  apply False.elim
  apply kb_asymm k
  refine .inl ⟨_,m,?_⟩
  rw [eq_letter br,eq_letter bx,cr]
  exact ⟨sn _,.inr (ss.mpr h)⟩

def NoPath (T : N M → Prop) :=
  ∀ f, Inside f → (∀ n, ∃ w, T w ∧ Pre (tab n f) w) → False

theorem kb_min {T : N M → Prop} (wf : NoPath T) (d : LocalPred M P)
    (sub : ∀ i, P i → T i) (live : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → ¬ KB j i := by
  apply Classical.byContradiction
  intro e
  have noMin (r) (p : P r) : ∃ x, P x ∧ KB x r :=
    Classical.byContradiction fun h => e ⟨r,p,fun j u l => h ⟨j,u,l⟩⟩
  have z (r : N M) : Pre (cp 0 0) r := by
    unfold Pre; rw [lo_cp]
    exact ⟨zle _,fun i l => (lt0 i l).elim⟩
  obtain ⟨i,p⟩ := live
  obtain ⟨f,a,h⟩ := branch (P:=Greedy P) (greedyD (P:=P) d)
    ⟨⟨i,p,z i⟩,fun _ x _ _ _ _ => z x⟩
    (fun _ _ _ g => greedy_step (P:=P) d g noMin)
  apply wf f a
  intro n
  obtain ⟨w,q,l⟩ := (h n).1
  exact ⟨w,sub _ q,l⟩

def Desc (o : Real M) (w : N M) :=
  ∀ i, i < lo w → Dom o (look w i) ∧ (S i < lo w → Lt o (look w (S i)) (look w i))

theorem descD (a : RV A X) (b : Num A I) : D A (fun z => Desc (X z) (I z)) := by
  apply D.allN
  let i := Num.norm (V.last A)
  exact (i.lt b.up.lo).imp ((domD a.up (b.up.look i)).and
    ((i.s.lt b.up.lo).imp (ltD a.up (b.up.look i.s) (b.up.look i))))

def Chart (M : Model.{u}) (R : Real M → Real M) :=
  ∀ {Γ : Type u} {A : Ctx M Γ} {X : Γ → Real M}, RV A X → RV A (fun a => R (X a))

def Tree (R : Real M → Real M) (w : N M) := ∃ x, Desc (R x) w

variable {R : Real M → Real M}

theorem treeD (h : Chart M R) : LocalPred M (Tree R) := by
  intro Γ A I i
  apply D.exR
  exact descD (h (RV.view (V.last A))) i.up

theorem tree_wf (d : Chart M R) (well : ∀ x, Well (R x))
    (cont : ∀ x i, ∃ n, ∀ y, Agree x y n → bit (R x) i = bit (R y) i) :
    NoPath (Tree R) := by
  intro f hf h
  let Q := fun (x : Real M) (k : N M) => ∀ i, i < k → Lt (R x) (f (S i)) (f i)
  have dQ : SliceD M Q := by
    intro Γ A X I x k
    apply D.allN
    let i := Num.norm (V.last A)
    exact (i.lt k.up).imp (ltD (d x.up) ((FnV.fixed hf).call i.s) ((FnV.fixed hf).call i))
  have live (k) : ∃ x, Q x k := by
    obtain ⟨w,⟨x,c⟩,a,b⟩ := h (S k)
    rw [lo_tab] at a b
    refine ⟨x,fun i l => ?_⟩
    have j := trans l (next _)
    have t := ss.mpr l
    have p := (c i (tll j a)).2 (tll t a)
    rw [← b _ j,← b _ t,look_tab hf j,look_tab hf t] at p
    exact p
  have closed (x k) (p : ¬Q x k) : ∃ n, ∀ y, Agree x y n → ¬Q y k := by
    obtain ⟨i,b⟩ := not_forall.mp p
    have a : i < k := Classical.byContradiction fun t => b (fun l => (t l).elim)
    obtain ⟨n,v⟩ := cont x (cp (S (f (S i))) (f i))
    exact ⟨n,fun y l q => b (fun _ => (v y l).trans (q i a))⟩
  obtain ⟨x,p⟩ := compact (Q:=Q) dQ (fun _ _ _ l q i t => q i (tll t l)) closed live
  have t (i) := p (S i) i (next _)
  exact (well x).noBranch hf ((well x).1.1 _ _ (t 0)).2 t

end MartinLR.Hyp
