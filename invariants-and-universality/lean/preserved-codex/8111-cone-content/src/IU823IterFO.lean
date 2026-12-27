import IU823Ord
open IU16410
noncomputable section
namespace IU823FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 450000
set_option maxRecDepth 2500
variable {Γ Δ : Type u} {A : Ctx M Γ} {B : Ctx M Δ}
variable {p q : Γ → Prop} {f g : Γ → M.obj} {i j k : Γ → N M}

theorem Num.cond (hp : D A p) (hi : Num A i) (hj : Num A j) [DecidablePred p] :
    Num A (fun a => if p a then i a else j a) := by
  unfold Num
  simp only [apply_ite N.v]
  exact V.ite hp hi hj

theorem Num.pick {r : Γ → N M → Prop}
    (d : D A.up (fun x => r x.1 (asN M x.2))) :
    Num A (fun a => IU823FO.pick (0 : N M) (r a)) := by
  have aux : V A (fun a => IU823FO.pick M.empty (fun x => M.mem x M.omega ∧ r a (asN M x))) :=
    V.pick (r:=fun a x => M.mem x M.omega ∧ r a (asN M x)) (V.const _)
      (((V.last A).mem (V.const _)).and d)
  unfold Num
  suffices ∀ (p : N M → Prop), (IU823FO.pick (0 : N M) p).v =
      IU823FO.pick M.empty (fun x => M.mem x M.omega ∧ p (asN M x)) by
    exact (congrArg (V A) (funext (fun a => this (r a)))).mpr aux
  intro P
  rw [pick_iff]
  rcases (pick_iff (0 : N M) P _).mp rfl with ⟨h,e⟩|⟨h,e⟩
  · refine .inl ⟨⟨N.ok _,by rwa [asN_v]⟩,fun z hz => ?_⟩
    let n : N M := ⟨z,hz.1⟩
    have q : P n := by rw [← asN_v n]; exact hz.2
    exact congrArg N.v (e n q)
  · refine .inr ⟨congrArg N.v h,?_⟩
    rintro ⟨x,⟨hx,hp⟩,he⟩
    let n : N M := ⟨x,hx⟩
    refine e ⟨n,by rw [← asN_v n]; exact hp,fun z hz => N.ext ?_⟩
    exact he _ ⟨z.ok,by rwa [asN_v]⟩

theorem graph_exists {t : N M → N M}
    (d : Num (base M) (fun x => t (asN M x))) : Inside t := by
  obtain ⟨b,h⟩ := replace M.omega ((V.root M).ord d.v)
  refine ⟨b,fun y => (h y).trans ⟨?_,?_⟩⟩
  · rintro ⟨x,hx,rfl⟩
    let n : N M := ⟨x,hx⟩
    exact ⟨n,congrArg (fun z => M.ordered x (t z).v) (asN_v n)⟩
  · rintro ⟨n,rfl⟩
    exact ⟨_,n.ok,by rw [asN_v]⟩

theorem Graph.val_eq {t : N M → N M} {s : M.obj} (h : Graph t s) (i : N M) :
    val M s i = t i := by
  have he : read M s i.v = (t i).v := by
    apply pick_spec (p:=M.atPair s i.v) ((h _).mpr ⟨i,rfl⟩)
    intro z hz
    obtain ⟨j,eq⟩ := (h _).mp hz
    obtain ⟨e,d⟩ := op_inj (M:=M) eq
    obtain rfl := N.ext e
    exact d
  rw [val,he,asN_v]
theorem Graph.eq {t : N M → N M} {s u : M.obj} (h : Graph t s) (k : Graph t u) :
    s = u := M.ext _ _ fun y => (h y).trans (k y).symm

theorem D.trace {g : Γ → N M → N M → N M}
    (hb : Num A i) (hn : Num A j) (hf : V A f)
    (hg : Num A.up.up (fun a => g a.1.1 (asN M a.1.2) (asN M a.2))) :
    D A (fun a => Trace (i a) (g a) (j a) (f a)) := by
  have k : D A (fun a => val M (f a) 0 = i a ∧
      ∀ x y : N M, x < j a → val M (f a) x = y → val M (f a) (S x) = g a x y) := by fo
  exact k.congr fun a => ⟨fun h => ⟨h.1,fun x e => h.2 x _ e rfl⟩,
    fun h => ⟨h.1,by rintro x y e rfl; exact h.2 x e⟩⟩

theorem Num.iter {s : Γ → N M → N M → N M} (hb : Num A i) (hn : Num A j)
    (hs : Num A.up.up (fun a => s a.1.1 (asN M a.1.2) (asN M a.2))) :
    Num A (fun a => IU823FO.iter (i a) (s a) (j a)) := by
  apply Num.pick
  apply D.ex
  apply D.and
  · apply D.trace hb.up.up hn.up.up (V.last _)
    apply V.pull (B:=A.up.up.up.up) (r:=fun p => ((p.1.1.1.1,p.1.2),p.2)) hs
    intro t ht
    rcases ht with rfl|⟨u,hu,rfl⟩
    · exact .inl rfl
    rcases hu with rfl|⟨v,hv,rfl⟩
    · exact .inr ⟨_,.inl rfl,rfl⟩
    exact .inr ⟨_,.inr ⟨_,.inr ⟨_,.inr ⟨v,hv,rfl⟩,rfl⟩,rfl⟩,rfl⟩
  · fo

def Step (g : N M → N M → N M) := ∀ {Γ : Type u} {A : Ctx M Γ} {i j : Γ → N M},
  Num A i → Num A j → Num A (fun a => g (i a) (j a))

variable {b n : N M} {s : N M → N M → N M}

theorem trace_exists (b : N M) (hs : Step s) (n : N M) : ∃ f, Trace b s n f := by
  apply D.ind (r:=fun n => ∃ f, Trace b s n f) _ _ _ n
  · apply D.ex; apply D.trace <;> first | apply hs <;> fo | fo
  · obtain ⟨f,h⟩ := graph_exists (t:=fun _ => b) (Num.const _)
    exact ⟨f,h.val_eq _,fun i hi => (lt0 _ hi).elim⟩
  intro i ih
  obtain ⟨f,h⟩ := ih
  let y := s i (val M f i)
  obtain ⟨g,hg⟩ := graph_exists (M:=M)
    (t:=fun k => if k = S i then y else val M f k) (by apply Num.cond <;> fo)
  refine ⟨g,?_,fun k hk => ?_⟩
  · rw [hg.val_eq,ite_eq_right (Ne.symm (sn i)),h.1]
  rw [hg.val_eq,hg.val_eq,ite_eq_right (ne_of_lt hk)]
  rcases ltS.mp hk with rfl|u
  · rw [ite_eq_left rfl]
  · rw [ite_eq_right (ne_of_lt (ss.mpr u)),h.2 _ u]

theorem Trace.final {f g : M.obj} (h : Trace b s n f) (k : Trace b s n g) :
    val M f n = val M g n := by
  suffices ∀ i : N M, i ≤ n → val M f i = val M g i from this _ (refl _)
  intro i
  apply D.ind (r:=fun i => i ≤ n → val M f i = val M g i) _ (fun _ => h.1.trans k.1.symm) _ i
  · fo
  intro j ih e
  rw [h.2 _ (Sle.mp e),k.2 _ (Sle.mp e),ih (.inr (Sle.mp e))]

theorem Trace.unique {f : M.obj} (h : Trace b s n f) : iter b s n = val M f n := by
  apply pick_spec ⟨f,h,rfl⟩
  rintro z ⟨g,k,rfl⟩
  exact k.final h

theorem iter_zero (b : N M) (hs : Step s) : iter b s 0 = b := by
  obtain ⟨f,h⟩ := trace_exists b hs 0
  exact h.unique.trans h.1

theorem iter_succ (b : N M) (hs : Step s) (n : N M) : iter b s (S n) = s n (iter b s n) := by
  obtain ⟨f,h⟩ := trace_exists b hs (S n)
  have k : Trace b s n f := ⟨h.1,fun i e => h.2 i (ltS.mpr (.inr e))⟩
  rw [h.unique,k.unique,h.2 n (next n)]
end IU823FO
