import IU332Uniform
open IU16410 IU823FO IU311Internal
noncomputable section
namespace IU332AD
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000

def code (M : Model.{u}) (j z : M.obj) :=
  cut M M.omega fun k => ∃ a, M.mem a z ∧ read M j a = k
def words (M : Model.{u}) (j i x : M.obj) :=
  cut M (Cantor M) fun w => ∃ z, layer M x i z ∧ w = code M j z

variable {Γ : Type u} {A : Ctx M Γ} {a b c : Γ → M.obj}
theorem vCode (h : V A a) (k : V A b) : V A fun v => code M (a v) (b v) := by
  unfold code
  layerfo
theorem vWords (h : V A a) (k : V A b) (w : V A c) :
    V A fun v => words M (a v) (b v) (c v) := by
  unfold words
  repeat' first | with_reducible apply vCode | layerstep

variable {j i x y T z w : M.obj}

theorem memCode (j z k : M.obj) : M.mem k (code M j z) ↔
    M.mem k M.omega ∧ ∃ a, M.mem a z ∧ read M j a = k :=
  mem_cut _ (by layerfo) _

theorem codeReal (j z : M.obj) : M.mem (code M j z) (Cantor M) :=
  (M.power_spec _ _).mpr fun _ h => ((memCode _ _ _).mp h).1

theorem memWords (j i x w : M.obj) : M.mem w (words M j i x) ↔
    ∃ z, layer M x i z ∧ w = code M j z := by
  unfold words
  rw [mem_cut _ (by repeat' first | with_reducible apply vCode | layerstep)]
  exact ⟨And.right,fun h => ⟨by obtain ⟨_,_,rfl⟩ := h; exact codeReal _ _,h⟩⟩

theorem wordsX (hx : HC M x) (j i : M.obj) : Xh M (words M j i x) := by
  obtain ⟨T,m,tr,hit,emb⟩ := hx
  let inv (k : M.obj) := pick M.empty fun z => M.mem z T ∧ read M m z = k
  have vi {Δ : Type u} {B : Ctx M Δ} {f : Δ → M.obj} (h : V B f) :
      V B fun v => inv (f v) := by
    unfold inv
    apply V.pick (V.const _)
    layerfo
    exact h.up
  obtain ⟨p,hp,eq⟩ := map_exists M.omega
    (f:=fun k => if layer M x i (inv k) then code M j (inv k) else blank M)
    (by repeat' first | with_reducible apply vi | with_reducible apply vCode | layerstep)
  refine ⟨p,⟨hp,fun k hk => ?_⟩,fun w => ?_⟩
  · rw [eq k hk,letter_iff]
    split
    · exact .inl (codeReal _ _)
    · exact .inr rfl
  rw [memWords]
  constructor
  · rintro ⟨z,hz,rfl⟩
    have zt := hz.1 T tr hit
    have e : inv (read M m z) = z := pick_spec ⟨zt,rfl⟩ fun _ k =>
      emb.2.1 _ _ k.1 zt k.2
    exact ⟨codeReal _ _,⟨_,emb.2.2 _ zt⟩,by
      change read M p (read M m z) = _
      rw [eq _ (emb.2.2 _ zt),e,ite_eq_left hz]⟩
  · rintro ⟨hw,k,rfl⟩
    rw [eq k.v k.ok] at hw ⊢
    split
    · rename_i hz
      exact ⟨_,hz,rfl⟩
    · rename_i hn
      rw [ite_eq_right hn] at hw
      exact (blank_invalid M hw).elim

theorem codeInj (emb : Emb M T M.omega j) (hz : M.sub z T) (hw : M.sub w T)
    (eq : code M j z = code M j w) : z = w := by
  have sub (u v) (hu : M.sub u T) (hv : M.sub v T) (e : code M j u = code M j v) :
      M.sub u v := by
    intro a ha
    have k := (memCode j u _).mpr ⟨emb.2.2 _ (hu _ ha),a,ha,rfl⟩
    rw [e,memCode] at k
    obtain ⟨_,b,hb,r⟩ := k
    exact emb.2.1 _ _ (hv _ hb) (hu _ ha) r ▸ hb
  exact M.ext _ _ fun a => ⟨sub _ _ hz hw eq a,sub _ _ hw hz eq.symm a⟩

theorem wordsInc (emb : Emb M T M.omega j)
    (u : ∀ z, layer M x i z → M.sub z T) (v : ∀ z, layer M y i z → M.sub z T) :
    M.sub (words M j i x) (words M j i y) ↔ Incl M x y i := by
  constructor
  · intro h z hz
    obtain ⟨w,hw,eq⟩ := (memWords _ _ _ _).mp
      (h _ ((memWords _ _ _ _).mpr ⟨z,hz,rfl⟩))
    exact (codeInj emb (u _ hz) (v _ hw) eq).symm ▸ hw
  · intro h w hw
    obtain ⟨z,hz,rfl⟩ := (memWords _ _ _ _).mp hw
    exact (memWords _ _ _ _).mpr ⟨z,h _ hz,rfl⟩

variable {f e l : M.obj}
theorem actual_list (r : Roots M f) (c : Copy M e l) (sp : Span M f e i) :
    ∃ h, Emb M (XS M) (SetsH M) h ∧ ∀ s t, X M s → X M t →
      (M.sub (read M h s) (read M h t) ↔ Incl M (root M f e s) (root M f e t) i) := by
  have ok (s) (hs : Xh M s) : HC M (root M f e s) := r.2 _ (c.2.2.1 _ hs)
  obtain ⟨T,j,tr,hx,emb⟩ := ok _ (empty_Xh M)
  have inside (s) (hs : X M s) (z) (hz : layer M (root M f e s) i z) : M.sub z T := by
    intro w hw
    have n := hz.1.child hw
    by_cases d : s = M.empty
    · subst s; exact n T tr hx
    have lt := rank_lt (hz.1.good (ok s hs.1)) hw
    rw [hz.2] at lt
    exact (((sp _ _ hs.1 (empty_Xh M) d).prev lt).1 w ⟨n,rfl⟩).1 T tr hx
  obtain ⟨h,on,readback⟩ := map_exists (XS M)
    (f:=fun s => words M j i (root M f e s)) (by
      unfold root
      apply vWords <;> layerfo)
  have cmp (s t) (hs : X M s) (ht : X M t) :
      M.sub (read M h s) (read M h t) ↔ Incl M (root M f e s) (root M f e t) i := by
    rw [readback s ((memXS _ _).mpr hs),readback t ((memXS _ _).mpr ht)]
    exact wordsInc emb (inside s hs) (inside t ht)
  refine ⟨h,⟨on,?_,?_⟩,cmp⟩
  · intro s t a b eq
    have hs := (memXS M s).mp a
    have ht := (memXS M t).mp b
    apply byContradiction
    intro d
    exact (sp _ _ hs.1 ht.1 d).2.1 ⟨(cmp _ _ hs ht).mp (by rw [eq]; exact fun _ p => p),
      (cmp _ _ ht hs).mp (by rw [eq]; exact fun _ p => p)⟩
  · intro s a
    rw [readback s a,mem_setsH]
    exact wordsX (ok s ((memXS _ _).mp a).1) _ _

end IU332AD
