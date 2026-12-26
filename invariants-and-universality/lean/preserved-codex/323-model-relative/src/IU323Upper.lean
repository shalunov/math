import IU323Tuple
open IU16410 IU823FO Classical
noncomputable section
namespace IU323
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {a b c : M.obj} {f g : Γ → M.obj}
set_option maxHeartbeats 1500000
set_option maxRecDepth 3500
variable {I : Type} [Finite I] {n : Nat}

def tagged (M : Model.{u}) (s : Fin n → M.obj) :=
  support M (fun i => pushSet M (tag M i) (s i))
def readTags (M : Model.{u}) (n : Nat) (z : M.obj) :=
  tagged M (fun i : Fin n => read M z (tag M i))
theorem vtags (n : Nat) : V (base M) (readTags M n) := by
  unfold readTags tagged support
  apply V.su; apply vran; intro i
  exact vpush (V.const _) ((V.root M).rd (V.const _))

theorem tagsPack (s : Fin n → M.obj) : readTags M n (pack M true s) = tagged M s :=
  congrArg (tagged M) (funext (readPack _))
theorem tagsSmall {s : Fin n → M.obj} (h : ∀ i, Small M (s i)) : Small M (tagged M s) :=
  smSupport fun i => pushed _ (h i).2

theorem tagsInj {s t : Fin n → M.obj} (u : ∀ i, Small M (s i)) (v : ∀ i, Small M (t i))
    (e : tagged M s = tagged M t) : s = t := by
  have inc {s t : Fin n → M.obj} (hs : ∀ i, Small M (s i)) (ht : ∀ i, Small M (t i))
      (w : tagged M s = tagged M t) (i : Fin n) : M.sub (s i) (t i) := by
    intro x hx
    have h : M.mem (zip M (tag M i) x) (tagged M s) :=
      inSupport.mpr ⟨i,(memPush _).mpr ⟨x,hx,rfl⟩⟩
    rw [w] at h
    obtain ⟨j,hj⟩ := inSupport.mp h
    obtain ⟨y,hy,q⟩ := (memPush _).mp hj
    obtain ⟨k,rfl⟩ := zip_inj (numC _) ((hs i).1 _ hx) (numC _) ((ht j).1 _ hy) q
    obtain rfl := tagInj (M:=M) (i:=i) (j:=j) k
    exact hy
  exact funext fun i => M.ext _ _ fun x => ⟨inc u v e i x,inc v u e.symm i x⟩

def Packed (M : Model.{u}) (o : Bool) (n : Nat) (a : M.obj) :=
  ∀ z, M.mem z a → ∃ s : Fin n → M.obj, (∀ i, Small M (s i)) ∧ pack M o s = z
theorem upperX (o : Bool) (n : Nat) (h : Packed M o n a) : Emb M a (X M) := by
  cases o
  · apply unorderedBound n
    intro z hz
    obtain ⟨s,hs,rfl⟩ := h _ hz
    exact ⟨smSupport hs,List.ofFn s,List.length_ofFn,fun _ => memRan.trans List.mem_ofFn.symm⟩
  · apply emb (vpad (vtags n))
    constructor
    · intro z hz
      obtain ⟨s,hs,rfl⟩ := h _ hz
      simp only [tagsPack]
      exact padX (tagsSmall hs).2
    · intro z w hz hw e
      obtain ⟨s,hs,rfl⟩ := h _ hz
      obtain ⟨t,ht,rfl⟩ := h _ hw
      simp only [tagsPack] at e
      exact congrArg _ (tagsInj hs ht (pad_inj (tagsSmall hs) (tagsSmall ht) e))

theorem upperC (o : Bool) (n : Nat) (u : Small M b)
    (h : ∀ z, M.mem z a → ∃ s : Fin n → M.obj, (∀ i, Small M (s i)) ∧
      support M s = b ∧ pack M o s = z) : Emb M a (C M) := by
  cases o
  · apply fixedBound n u
    intro z hz
    obtain ⟨s,_,k,rfl⟩ := h _ hz
    exact ⟨k,List.ofFn s,List.length_ofFn,fun _ => memRan.trans List.mem_ofFn.symm⟩
  · let t : Fin n → M.obj := fun _ => b
    obtain ⟨s,hs⟩ := (tagsSmall (s:=t) (fun _ => u)).2
    have sub (z : M.obj) (hz : M.mem z a) : M.sub (readTags M n z) (tagged M t) := by
      obtain ⟨r,_,k,rfl⟩ := h _ hz
      rw [tagsPack]
      intro x hx
      obtain ⟨i,hi⟩ := inSupport.mp hx
      obtain ⟨y,hy,rfl⟩ := (memPush _).mp hi
      have hb : M.mem y b := k ▸ inSupport.mpr ⟨i,hy⟩
      exact inSupport.mpr ⟨i,(memPush _).mpr ⟨y,hb,rfl⟩⟩
    apply emb (vpattern s (vtags n))
    refine ⟨fun _ _ => patternC _ _,fun z w hz hw e => ?_⟩
    have l := pattern_inj hs (sub z hz) (sub w hw) e
    obtain ⟨r,hr,_,rfl⟩ := h _ hz
    obtain ⟨q,hq,_,rfl⟩ := h _ hw
    rw [tagsPack,tagsPack] at l
    exact congrArg _ (tagsInj hr hq l)

end IU323
