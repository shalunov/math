import IU311Recode
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

variable {I ar ops e w d L x u g n t y Catalog : M.obj}

def physical (M : Model.{u}) (I ar ops e w : M.obj) :=
  cut M (Cantor M) fun r => ∀ j, M.mem j I → ∀ t, Vector M (read M ar j) t →
    Injects M (read M ar j) t → InList M ar ops e j t w → Seen M (read M ar j) t r

theorem support_exists (ho : Occurs M I ar ops e w) :
    Support M I ar ops e w (physical M I ar ops e w) := by
  intro r
  unfold physical Seen InList act
  rw [mem_cut _ (by repeat' first | with_reducible apply vTab | with_reducible apply dVector | step311)]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨j,hj,t,ht,hi,hw⟩ := ho
  obtain ⟨i,hi',hr⟩ := h j hj t ht hi hw
  exact (ht.2 i hi').sub _ hr

theorem support_unique {a b : M.obj} (ha : Support M I ar ops e w a) (hb : Support M I ar ops e w b) :
    a = b := M.ext _ _ fun i => (ha i).trans (hb i).symm

def dataOf (M : Model.{u}) (g z : M.obj) :=
  pick M.empty fun D => Win M D ∧ ∃ k j, point M g D k j = z

theorem data_point (h : Bank M g) (hd : Win M d) (k j : N M) :
    dataOf M g (point M g d k j) = d := by
  apply pick_spec ⟨hd,k,j,rfl⟩
  rintro E ⟨he,l,i,eq⟩
  exact (h.unique he hd eq).1

theorem data_win (h : Bank M g) (z : M.obj) : Win M (dataOf M g z) := by
  by_cases ex : ∃ D, Win M D ∧ ∃ k j, point M g D k j = z
  · obtain ⟨D,hd,k,j,rfl⟩ := ex
    rwa [data_point h hd]
  · unfold dataOf pick
    split
    · rename_i hu
      exact hu.choose_spec.1.1
    · exact ⟨small_empty M,empty_sub _⟩

def Payload (M : Model.{u}) (g a : M.obj) :=
  cut M (Cantor M) fun r => ∃ z, M.mem z a ∧ M.mem r (dataOf M g z)

theorem payload_iff (g a r : M.obj) :
    M.mem r (Payload M g a) ↔ M.mem r (Cantor M) ∧ ∃ z, M.mem z a ∧ M.mem r (dataOf M g z) := by
  unfold Payload dataOf Win point token
  exact mem_cut _ (by repeat' first | with_reducible apply V.pick | step311) _

theorem finite_payload {a : M.obj} (h : Bank M g) (ha : Small M a) :
    Win M (Payload M g a) := by
  have hv : V (base M) (dataOf M g) := by unfold dataOf Win point token; apply V.pick <;> obj311
  obtain ⟨s,hs⟩ := IU823FO.replace a hv
  have sm := ha.image hv (b:=s) (fun y => (hs y).trans
    (exists_congr fun _ => and_congr_right fun _ => eq_comm))
  have flat := sm.flatten (by
    intro i hi
    obtain ⟨z,_,rfl⟩ := (hs i).mp hi
    exact (data_win h _).1)
  refine ⟨flat.subset ?_,fun r hr => ((payload_iff _ _ _).mp hr).1⟩
  intro r hr
  obtain ⟨_,z,hz,he⟩ := (payload_iff _ _ _).mp hr
  exact (M.union_spec _ _).mpr ⟨_,(hs _).mpr ⟨_,hz,rfl⟩,he⟩

theorem payload_seen {a : M.obj} (h : Bank M g) (ht : Vector M n t)
    (all : ∀ z, M.mem z a → Seen M n (act M (build M g) n t) z) :
    ∀ r, M.mem r (Payload M g a) → Seen M n t r := by
  intro r hr
  obtain ⟨_,z,hz,hd⟩ := (payload_iff _ _ _).mp hr
  obtain ⟨i,hi,he⟩ := all _ hz
  rw [(act_spec _ _ _).2 _ hi,(build_spec _).2 _ (ht.2 _ hi),batch_spec h] at he
  obtain ⟨D,hD,hs,k,j,rfl⟩ := he
  rw [data_point h hD] at hd
  exact ⟨_,hi,hs _ hd⟩

theorem payload_transport {a t' : M.obj} (h : Bank M g) (ht : Vector M n t)
    (ht' : Vector M n t') (agree : ∀ r, M.mem r (Payload M g a) → ∀ i,
      M.mem i n → (M.mem r (read M t i) ↔ M.mem r (read M t' i))) :
    ∀ z, M.mem z a → ∀ i, M.mem i n →
      (M.mem z (read M (act M (build M g) n t) i) ↔
       M.mem z (read M (act M (build M g) n t') i)) := by
  intro z hz i hi
  rw [(act_spec _ _ _).2 _ hi,(act_spec _ _ _).2 _ hi,
    (build_spec _).2 _ (ht.2 _ hi),(build_spec _).2 _ (ht'.2 _ hi),
    batch_spec h,batch_spec h]
  have sub (D) (hD : Win M D) (he : ∃ k j, point M g D k j = z) :
      M.sub D (read M t i) ↔ M.sub D (read M t' i) := by
    obtain ⟨k,j,rfl⟩ := he
    apply forall_congr'
    intro r
    apply forall_congr'
    intro hr
    exact agree r ((payload_iff _ _ _).mpr ⟨hD.2 _ hr,_,hz,by rw [data_point h hD]; exact hr⟩) _ hi
  exact ⟨fun ⟨D,hD,hd,he⟩ => ⟨D,hD,(sub D hD he).mp hd,he⟩,
    fun ⟨D,hD,hd,he⟩ => ⟨D,hD,(sub D hD he).mpr hd,he⟩⟩


theorem tuple_pads (ht : Vector M n t) (hn : M.mem n M.omega) :
    ∃ f, On M n f ∧ ∀ i, M.mem i n → Pad M (read M f i) ∧ Ranges M (read M f i) (read M t i) := by
  have h : Small M n := small_nat ⟨_,hn⟩
  apply h.induct (P:=fun a => ∃ f, On M a f ∧
    ∀ i, M.mem i a → Pad M (read M f i) ∧ Ranges M (read M f i) (read M t i))
  · obj311
  · exact ⟨_,(family_empty M (Xh M)).2.1,fun _ hi => (M.empty_spec _ hi).elim⟩
  rintro a _ ⟨f,_,hf⟩ j hj _
  obtain ⟨p,hp,hr⟩ := ht.2 _ hj
  obtain ⟨g,hg,he⟩ := map_exists (adjoin M a j)
    (f:=fun i => if i = j then p else read M f i) (by apply V.ite <;> obj311)
  refine ⟨g,hg,fun i hi => ?_⟩
  rw [he _ hi]
  split
  · subst i
    exact ⟨hp,hr⟩
  · rename_i h
    exact hf _ (((adjoin_iff _ _ _).mp hi).resolve_right h)

theorem fresh_real (ht : Vector M n t) (hn : M.mem n M.omega) :
    ∃ r, M.mem r (Cantor M) ∧ ¬ Seen M n t r := by
  obtain ⟨f,_,hf⟩ := tuple_pads ht hn
  obtain ⟨r,hr⟩ := sep M.omega
    (p:=fun a => ¬ M.mem a (read M (read M f (lo (asN M a)).v) (hi (asN M a)).v))
    (by obj311)
  refine ⟨r,(M.power_spec _ _).mpr (fun _ h => ((hr _).mp h).1),?_⟩
  rintro ⟨i,hi,hm⟩
  obtain ⟨_,j,rfl⟩ := ((hf i hi).2 _).mp hm
  let k : N M := ⟨i,bounded_nat ⟨n,hn⟩ i hi⟩
  have e := hr (cp k j).v
  rw [and_iff_right (cp k j).ok,asN_v,lo_cp,hi_cp] at e
  exact iff_not_self e

end IU311Internal
