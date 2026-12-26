import IU311Finite
open IU16410 IU823FO
noncomputable section
namespace IU311Internal
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 2800

variable {a b c d g : M.obj}

def Win (M : Model.{u}) (d : M.obj) := Small M d ∧ M.sub d (Cantor M)
def token (M : Model.{u}) (d : M.obj) (k j : N M) := M.ordered d (M.ordered k.v j.v)
def point (M : Model.{u}) (g d : M.obj) (k j : N M) := read M g (token M d k j)

def Tokens (M : Model.{u}) :=
  cut M (PairBound M (M.power (Cantor M)) (PairBound M M.omega M.omega))
    (fun t => ∃ d, Win M d ∧ ∃ k j : N M, token M d k j = t)

theorem in_tokens {d : M.obj} (hd : Win M d) (k j : N M) :
    M.mem (token M d k j) (Tokens M) := by
  unfold Tokens Win token
  rw [mem_cut _ (by obj311)]
  exact ⟨pair_mem ((M.power_spec _ _).mpr hd.2) (pair_mem k.ok j.ok),_,hd,k,j,rfl⟩

def Near (M : Model.{u}) (n : N M) (x y : M.obj) :=
  ∀ i : N M, i < n → (M.mem i.v x ↔ M.mem i.v y)

/-- Raw supply interface after coding finite sets, before choosing any
list or tuple. No generic statement about the outputs of operations. -/
structure Bank (M : Model.{u}) (g : M.obj) : Prop where
  graph : On M (Tokens M) g
  inject : Injects M (Tokens M) g
  real : ∀ d, Win M d → ∀ k j, M.mem (point M g d k j) (Cantor M)
  dense : ∀ d, Win M d → ∀ k x, M.mem x (Cantor M) → ∀ n l : N M,
    ∃ j, l ≤ j ∧ Near M n x (point M g d k j)

theorem Bank.unique (hg : Bank M g) {d e : M.obj} (hd : Win M d) (he : Win M e)
    {k j l i : N M} (h : point M g d k j = point M g e l i) :
    d = e ∧ k = l ∧ j = i := by
  obtain ⟨h₁,h₂⟩ := op_inj (hg.inject _ _ (in_tokens hd k j) (in_tokens he l i) h)
  exact ⟨h₁,N.ext (op_inj h₂).1,N.ext (op_inj h₂).2⟩

theorem Bank.fresh (hg : Bank M g) (hd : Win M d) (k : N M)
    {x : M.obj} (hx : M.mem x (Cantor M)) (n : N M) (hb : Small M b) :
    ∃ j, Near M n x (point M g d k j) ∧ ¬ M.mem (point M g d k j) b := by
  obtain ⟨l,hl⟩ := hb.bound (point M g d k) (by unfold point token; obj311)
    fun _ _ e => (hg.unique hd hd e).2.2
  obtain ⟨j,hj,h⟩ := hg.dense _ hd k _ hx n l
  exact ⟨j,h,hl j hj⟩

def Pack (M : Model.{u}) (a domains b f : M.obj) :=
  On M a f ∧ Injects M a f ∧
    ∀ i, M.mem i a → M.mem (read M f i) (read M domains i) ∧ ¬ M.mem (read M f i) b

theorem finite_packing {domains : M.obj} (ha : Small M a) (hb : Small M b)
    (h : ∀ i, M.mem i a → ∀ s, Small M s → ∃ y, M.mem y (read M domains i) ∧ ¬ M.mem y s) :
    ∃ f, Pack M a domains b f := by
  apply ha.induct (P:=fun t => ∃ f, Pack M t domains b f)
  · unfold Pack
    obj311
  · exact ⟨_,(family_empty M (Xh M)).2.1,fun i _ hi => (M.empty_spec _ hi).elim,
      fun i hi => (M.empty_spec _ hi).elim⟩
  rintro t ts ⟨f,_,fin,fit⟩ i hi hn
  obtain ⟨used,hs⟩ := IU823FO.replace t (f:=read M f) (by obj311)
  have su := (ha.subset ts).image (f:=read M f) (by obj311) (b:=used) (by
    intro y
    rw [hs]
    exact exists_congr fun _ => and_congr_right fun _ => eq_comm)
  obtain ⟨y,hy,hno⟩ := h i hi _ (hb.union su)
  obtain ⟨r,hr,he⟩ := map_exists (adjoin M t i) (f:=fun j => if j = i then y else read M f j)
    (by apply V.ite <;> obj311)
  have ey : read M r i = y := by rw [he _ ((adjoin_iff _ _ _).mpr (.inr rfl)),ite_eq_left rfl]
  have et (j) (hj : M.mem j t) : read M r j = read M f j := by
    rw [he _ ((adjoin_iff _ _ _).mpr (.inl hj)),ite_eq_right (show j ≠ i from fun e => hn (e ▸ hj))]
  have ne (j) (hj : M.mem j t) : read M r i ≠ read M r j := by
    rw [ey,et _ hj]
    exact fun e => hno ((plus_mem _ _ _ _).mpr (.inr ((hs _).mpr ⟨_,hj,e⟩)))
  refine ⟨r,hr,?_,?_⟩
  · intro j l hj hl eq
    rcases (adjoin_iff _ _ _).mp hj with h1|rfl <;>
      rcases (adjoin_iff _ _ _).mp hl with h2|rfl
    · rw [et _ h1,et _ h2] at eq
      exact fin _ _ h1 h2 eq
    · exact (ne _ h1 eq.symm).elim
    · exact (ne _ h2 eq).elim
    · rfl
  · intro j hj
    rcases (adjoin_iff _ _ _).mp hj with hj|rfl
    · rw [et _ hj]
      exact fit j hj
    · rw [ey]
      exact ⟨hy,fun e => hno ((plus_mem _ _ _ _).mpr (.inl e))⟩


def batch (M : Model.{u}) (g s : M.obj) :=
  cut M (Cantor M) fun z => ∃ D, Win M D ∧ M.sub D s ∧ ∃ k j, point M g D k j = z
def build (M : Model.{u}) (g : M.obj) := tab M (SetsH M) (batch M g)

theorem batch_spec (hg : Bank M g) (s z : M.obj) :
    M.mem z (batch M g s) ↔ ∃ D, Win M D ∧ M.sub D s ∧ ∃ k j, point M g D k j = z := by
  unfold batch Win point token
  rw [mem_cut _ (by obj311)]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨D,hD,_,k,j,rfl⟩ := h
  exact hg.real _ hD _ _

theorem build_spec (g : M.obj) : On M (SetsH M) (build M g) ∧
    ∀ s, Xh M s → read M (build M g) s = batch M g s := by
  have h := tab_spec (SetsH M) (f:=batch M g) (by unfold batch Win point token; obj311)
  exact ⟨h.1,fun _ hs => h.2 _ ((mem_setsH _ _).mpr hs)⟩

theorem carries (hg : Bank M g) (hd : Win M d) (k j : N M) (s : M.obj) :
    M.mem (point M g d k j) (batch M g s) ↔ M.sub d s := by
  rw [batch_spec hg]
  constructor
  · rintro ⟨e,he,h,k',j',eq⟩
    exact (hg.unique he hd eq).1 ▸ h
  · exact fun h => ⟨d,hd,h,k,j,rfl⟩

theorem sole {x : M.obj} (hx : M.mem x (Cantor M)) : Win M (M.singleton x) :=
  ⟨small_one _,fun _ hy => ((singleton_iff _ _).mp hy).symm ▸ hx⟩

theorem build_injective (hg : Bank M g) : Injects M (SetsH M) (build M g) := by
  intro s t hs ht he
  have xs := (mem_setsH _ _).mp hs
  have xt := (mem_setsH _ _).mp ht
  rw [(build_spec _).2 _ xs,(build_spec _).2 _ xt] at he
  apply M.ext
  intro x
  have transfer (u v) (h : Xh M u) (e : batch M g u = batch M g v) (hx : M.mem x u) :
      M.mem x v := by
    have h' := carries hg (sole (h.sub _ hx)) 0 0
    have k := (h' u).mpr (fun y hy => ((singleton_iff _ _).mp hy).symm ▸ hx)
    rw [e] at k
    exact (h' _).mp k x ((singleton_iff _ _).mpr rfl)
  exact ⟨transfer _ _ xs he,transfer _ _ xt he.symm⟩

theorem build_infinite (hg : Bank M g) {s : M.obj} (hs : Xh M s) :
    ∃ h, On M M.omega h ∧ Injects M M.omega h ∧
      ∀ i, M.mem i M.omega → M.mem (read M h i) (read M (build M g) s) := by
  have hd : Win M M.empty := ⟨small_empty M,empty_sub _⟩
  obtain ⟨h,hh,he⟩ := map_exists M.omega (f:=fun i => point M g M.empty (asN M i) 0)
    (by unfold point token; obj311)
  refine ⟨h,hh,?_,?_⟩
  · intro i j hi hj e
    rw [he i hi,he j hj] at e
    have en := (hg.unique hd hd e).2.1
    unfold asN at en
    simp only [dite_eq_left hi,dite_eq_left hj] at en
    exact congrArg N.v en
  · intro i hi
    rw [he i hi,(build_spec _).2 _ hs,carries hg hd]
    exact empty_sub _

variable {n t : M.obj}

theorem point_column (hg : Bank M g) (ht : Vector M n t) (hd : Win M d) (k j : N M) :
    Col M n (act M (build M g) n t) (point M g d k j) c ↔ Meet M n t d c := by
  unfold Col Meet
  apply forall_congr'
  intro i
  apply iff_congr Iff.rfl
  exact and_congr_right fun hi => by rw [(act_spec _ _ _).2 _ hi,
    (build_spec _).2 _ (ht.2 i hi),carries hg hd]; exact Iff.rfl

theorem occupied (hg : Bank M g) (ht : Vector M n t) (hc : c ≠ M.empty) :
    Shape M n t c ↔ ∃ z, M.mem z (Cantor M) ∧ Col M n (act M (build M g) n t) z c := by
  constructor
  · rintro (rfl|⟨d,hd,hs,h⟩)
    · exact (hc rfl).elim
    · exact ⟨_,hg.real _ ⟨hd,hs⟩ 0 0,(point_column hg ht ⟨hd,hs⟩ 0 0).mpr h⟩
  · rintro ⟨z,_,hz⟩
    have h : ∃ i, M.mem i c := by
      apply Classical.byContradiction
      exact fun hn => hc (M.ext _ _ fun i => ⟨fun hi => (hn ⟨_,hi⟩).elim,
        fun hi => (M.empty_spec _ hi).elim⟩)
    obtain ⟨i,hi⟩ := h
    obtain ⟨hin,hz'⟩ := (hz i).mp hi
    rw [(act_spec _ _ _).2 _ hin,(build_spec _).2 _ (ht.2 _ hin),batch_spec hg] at hz'
    obtain ⟨d,hd,_,k,j,rfl⟩ := hz'
    exact .inr ⟨_,hd.1,hd.2,(point_column hg ht hd k j).mp hz⟩


theorem unroll (hg : Bank M g) (ht : Vector M n t) {a c : M.obj} (ha : Small M a)
    (hc : c ≠ M.empty) (hm : Meet M n (act M (build M g) n t) a c) :
    Shape M n t c := by
  have ex : ∃ i, M.mem i c := by
    apply Classical.byContradiction
    exact fun h => hc (M.ext _ _ fun i => ⟨fun hi => (h ⟨_,hi⟩).elim,
      fun hi => (M.empty_spec _ hi).elim⟩)
  obtain ⟨r,hr⟩ := ex
  obtain ⟨hrn,mem⟩ := (hm r).mp hr
  rw [(act_spec _ _ _).2 r hrn,(build_spec _).2 _ (ht.2 r hrn)] at mem
  let P (v : M.obj) := ∃ D, Win M D ∧ ∀ i, M.mem i n →
    ((∀ z, M.mem z v → M.mem z (batch M g (read M t i))) ↔ M.sub D (read M t i))
  have fin : P a := by
    apply ha.induct (P:=P)
    · unfold P batch Win point token
      obj311
    · exact ⟨_,⟨small_empty M,empty_sub _⟩,fun _ _ => ⟨fun _ => empty_sub _,fun _ => empty_sub _⟩⟩
    rintro v _ ⟨D,hD,iff⟩ z hz _
    obtain ⟨E,hE,_,k,j,rfl⟩ := (batch_spec hg _ _).mp (mem _ hz)
    refine ⟨plusSet M D E,⟨hD.1.union hE.1,fun x hx =>
      ((plus_mem _ _ _ _).mp hx).elim (hD.2 x) (hE.2 x)⟩,fun i hi => ?_⟩
    constructor
    · intro h x hx
      rcases (plus_mem _ _ _ _).mp hx with hx|hx
      · exact (iff i hi).mp (fun z hz => h z ((adjoin_iff _ _ _).mpr (.inl hz))) _ hx
      · exact (carries hg hE k j _).mp (h _ ((adjoin_iff _ _ _).mpr (.inr rfl))) _ hx
    · intro h w hw
      rcases (adjoin_iff _ _ _).mp hw with hv|rfl
      · exact (iff i hi).mpr (fun y hy => h _ ((plus_mem _ _ _ _).mpr (.inl hy))) w hv
      · exact (carries hg hE k j _).mpr (fun y hy => h _ ((plus_mem _ _ _ _).mpr (.inr hy)))
  obtain ⟨D,hD,h⟩ := fin
  refine .inr ⟨D,hD.1,hD.2,fun i => (hm i).trans (and_congr_right fun hi => ?_)⟩
  rw [(act_spec _ _ _).2 _ hi,(build_spec _).2 _ (ht.2 _ hi)]
  exact h i hi

theorem shape_preserved (hg : Bank M g) (ht : Vector M n t) :
    EqualShape M n t (act M (build M g) n t) := by
  intro c
  constructor
  · rintro (h|⟨D,hD,hc,hm⟩)
    · exact .inl h
    have hd : Win M D := ⟨hD,hc⟩
    have e := (point_column hg ht hd 0 0).mpr hm
    have hz := sole (hg.real _ hd 0 0)
    refine .inr ⟨_,hz.1,hz.2,fun i => (e i).trans (and_congr_right fun _ => ?_)⟩
    exact ⟨fun h y hy => ((singleton_iff _ _).mp hy).symm ▸ h,fun h =>
      h _ ((singleton_iff _ _).mpr rfl)⟩
  · by_cases h : c = M.empty
    · exact fun _ => .inl h
    rintro (e|⟨D,hD,_,hm⟩)
    · exact .inl e
    exact unroll hg ht hD h hm

end IU311Internal
