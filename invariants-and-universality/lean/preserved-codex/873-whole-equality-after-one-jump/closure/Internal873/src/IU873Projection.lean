import IU873Swap
/-! Exact preservation and reflection of each dyadic outer-cover bound
under every internal injection of bit positions with an internal decoder. -/
open IU16410 IU823FO IU881 IU821FO Classical
noncomputable section
namespace IU873
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 1600000
set_option maxRecDepth 3800
variable {Γ : Type u} {A : Ctx M Γ} {i : Γ → N M} {x : Γ → Real M}


namespace Slots
variable (s : Slots M) {P : Real M → Prop} {k : N M}

def forward (E : Real M) (k n : N M) (a : Real M) :=
  ∃ j, j ≤ n ∧ (∀ t, t < j → s.f t < n) ∧ stage E k j (s.sample a)

theorem forwardD (E : Real M) (k : N M) : ChoiceDef M (s.forward E k) := by
  intro Γ A i a u v
  apply D.exN
  let j := Num.norm (V.last A)
  let t := Num.norm (V.last A.up)
  exact (j.le u.up).and ((D.allN (r:=fun x t => t < asN M x.2 → s.f t < i x.1)
    ((t.lt j.up).imp (((FnV.fixed s.hf).call t).lt u.up.up))).and
      (stageD (RV.const _) (Num.const _) j (s.sampleV v.up)))

theorem thin_pre (h : Thin P k) : Thin (fun a => P (s.sample a)) k := by
  obtain ⟨E,b,h⟩ := h
  have l (n) : Local n (s.forward E k n) := by
    rintro a c e ⟨j,u,v,t⟩
    refine ⟨j,u,v,stageL E k j _ _ ?_ t⟩
    intro i r
    rw [sample_bit,sample_bit]
    exact e _ (v _ r)
  refine pack_thin (s.forwardD E k) l (fun u _ ⟨j,v,w,r⟩ =>
    ⟨j,ll v u,fun i t => tll (w _ t) u,r⟩) ?_ ?_
  · intro n
    apply ll _ ((bound_iff E k).mp b n)
    apply stretch_mono
    change size _ _ ≤ size (stage E k n) n
    refine cost_map (f:=s.take n) (g:=s.fill n) (fun v => s.forwardD _ _ (Num.const n) v)
      (stageR _ _ _) (s.takeV (Num.const _)) (s.fillV (Num.const _)) (l n) ?_
      (fun _ _ _ _ r p => s.swap_inj p r)
    rintro a c ⟨j,u,v,t⟩
    refine stage_mono u _ (stageL E k j _ _ ?_ t)
    intro i r
    rw [sample_bit,take_bit,ite_eq_left (v i r)]
  · intro a t
    obtain ⟨j,p⟩ := (covered _ _ _).mp (h _ t)
    obtain ⟨m,r⟩ := finite_bound s.hf j
    exact ⟨plus j (S m),j,leP _ _,fun i e => tll (ltS.mpr (r i e)) (leQ _ _),p⟩

def fibre (E : Real M) (k n : N M) (b : Real M) :=
  ∀ a, stage E k n (s.fill n a b)

theorem fibreD (E : Real M) (k : N M) : ChoiceDef M (s.fibre E k) := by
  intro Γ A i b u v
  apply IU881.allR
  exact stageD (RV.const E) (Num.const k) u.up (s.fillV u.up (RV.view (V.last _)) v.up)

theorem fill_twice {n m : N M} (l : n ≤ m) (a b : Real M) :
    s.fill n (s.fill m a b) b = s.fill m a b := by
  apply Real.by_bit
  intro t
  rw [fill_bit]
  split
  next e => rw [fill_bit,ite_eq_left (And.intro e.1 (tll e.2 l))]
  rfl

def insertRow (b a : Real M) := tape fun t =>
  if s.f (s.g t) = t then bit b (s.g t) else bit a t

theorem insertV {y : Γ → Real M} (v : RV A x) (w : RV A y) :
    RV A (fun z => s.insertRow (x z) (y z)) := by
  let t := Num.norm (V.last A)
  let j := (FnV.fixed s.hg).call t
  exact FnV.tape (t:=fun z t => if s.f (s.g t) = t then bit (x z) (s.g t) else bit (y z) t)
    (Num.cond (((FnV.fixed s.hf).call j).eq t) (bitV v.up j) (bitV w.up t))

theorem insert_bit (b a : Real M) (t : N M) :
    bit (s.insertRow b a) t = if s.f (s.g t) = t then bit b (s.g t) else bit a t := by
  let j := Num.norm (V.root M)
  let v := (FnV.fixed s.hg).call j
  have h : Inside (fun t => if s.f (s.g t) = t then bit b (s.g t) else bit a t) :=
    graph_exists (Num.cond (((FnV.fixed s.hf).call v).eq j)
      (bitV (RV.const _) v) (bitV (RV.const _) j))
  rw [insertRow,h.bit_tape]
  split <;> exact bit_bool _ _

theorem sample_insert (b a : Real M) : s.sample (s.insertRow b a) = b := by
  apply Real.by_bit
  intro i
  rw [sample_bit,insert_bit,s.back,ite_eq_left rfl]

theorem fibre_cover (E : Real M) (k : N M) (b : Real M)
    (c : ∀ a, OpenAt E k (s.insertRow b a)) : ∃ n, s.fibre E k n b := by
  let F := fun n a => stage E k n (s.insertRow b a)
  have d : ChoiceDef M F :=
    fun i v => stageD (RV.const E) (Num.const k) i (s.insertV (RV.const _) v)
  have l (n) : Local n (F n) := by
    intro a a' t p
    refine stageL _ _ _ _ _ ?_ p
    intro j v
    rw [insert_bit,insert_bit]
    split
    · rfl
    exact t j v
  obtain ⟨n,h⟩ := compact_test d l (fun v _ => stage_mono v _) (fun a =>
    (covered _ _ _).mp (c a))
  obtain ⟨m,r⟩ := finite_bound s.hg n
  let j := plus n (S m)
  refine ⟨j,fun a => stage_mono (leP _ _) _ (stageL _ _ _ _ _ ?_ (h a))⟩
  intro t v
  have u : s.g t < j := tll (ltS.mpr (r t v)) (leQ _ _)
  simp only [insert_bit,fill_bit,and_iff_left u]

theorem thin_image (h : Thin (fun a => P (s.sample a)) k) : Thin P k := by
  obtain ⟨E,b,h⟩ := h
  have l (n) : Local n (s.fibre E k n) :=
    fun _ _ u t a => stageL _ _ _ _ _ (s.fill_local (fun _ _ => rfl) u) (t a)
  have m {i j : N M} (u : i ≤ j) (v) (t : s.fibre E k i v) : s.fibre E k j v := by
    intro a
    have w := t (s.fill j a v)
    rw [s.fill_twice u] at w
    exact stage_mono u _ w
  refine pack_thin (s.fibreD E k) l m ?_ ?_
  · intro n
    apply ll _ ((bound_iff E k).mp b n)
    apply stretch_mono
    change size _ _ ≤ size (stage E k n) n
    exact cost_map (f:=fun x a => s.fill n a x) (g:=fun x a => s.take n a x)
      (fun v => s.fibreD _ _ (Num.const n) v) (stageR _ _ _)
      (fun v w => s.fillV (Num.const _) w v) (fun v w => s.takeV (Num.const _) w v)
      (l n) (fun _ a v => v a) (fun _ _ _ _ r p => (s.swap_inj r p).symm)
  intro x v
  exact s.fibre_cover _ _ _ (fun a => h _ (by simpa only [sample_insert] using v))

theorem thin_equiv (P : Real M → Prop) (k : N M) :
    Thin (fun a => P (s.sample a)) k ↔ Thin P k := ⟨s.thin_image,s.thin_pre⟩

theorem fair_equiv (P : Real M → Prop) :
    Fair M (fun a => P (s.sample a)) ↔ Fair M P := by
  rw [fair_iff,fair_iff]
  exact forall_congr' fun k => s.thin_equiv (fun a => ¬P a) k

end Slots
end IU873
