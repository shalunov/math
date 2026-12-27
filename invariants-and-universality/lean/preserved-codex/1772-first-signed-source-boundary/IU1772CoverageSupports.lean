import IU1772CoverageShift
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 480000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed
open IUActualGroundForcing ZFSet
variable {M D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {P : InternalForcing M}

/-! Binary unions and projections of actual short supports. -/

theorem small_union (W : Space M) (hn : n ∈ M) (reg : Regular M n)
    (ha : a ∈ M) (hb : b ∈ M) (sa : SmallIn M n a) (sb : SmallIn M n b) :
    SmallIn M n (a ∪ b) := by
  have dm := diff_mem W hb ha
  obtain ⟨k,hk,_,f,fm,F⟩ := sa
  obtain ⟨l,hl,_,L⟩ := small_sub W hn sb dm (fun _ e => (mem_sdiff.mp e).1)
  obtain ⟨c,hc,sub,h⟩ := shift_interval W hn reg hk hl
  obtain ⟨g,gm,G⟩ := compose_injections W dm (W.down hn hl)
    (diff_mem W (W.down hn hc) (W.down hn hk)) L h
  have disj {x y z} (p : pair x z ∈ f) (q : pair y z ∈ g) : False :=
    (mem_sdiff.mp (pair_mem_prod.mp (G.1.1 q)).2).2 (pair_mem_prod.mp (F.1.1 p)).2
  have diff {x y z} (p : pair x y ∈ f) (q : pair x z ∈ g) : False :=
    (mem_sdiff.mp (pair_mem_prod.mp (G.1.1 q)).1).2 (pair_mem_prod.mp (F.1.1 p)).1
  refine ⟨c,hc,reg.1.1.sub hc,_,W.union fm gm,⟨?_,?_⟩,?_⟩
  · intro z hz
    rcases mem_union.mp hz with e|e
    · obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp (F.1.1 e)
      exact pair_mem_prod.mpr ⟨mem_union.mpr (.inl hx),sub hy⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp (G.1.1 e)
    exact pair_mem_prod.mpr ⟨mem_union.mpr (.inr (mem_sdiff.mp hx).1),(mem_sdiff.mp hy).1⟩
  · intro x hx
    by_cases e : x ∈ a
    · obtain ⟨w,fw,u⟩ := F.1.2 _ e
      exact ⟨_,mem_union.mpr (.inl fw),fun _ m => (mem_union.mp m).elim (u _) fun k => (diff fw k).elim⟩
    obtain ⟨w,gw,u⟩ := G.1.2 _ (mem_sdiff.mpr ⟨(mem_union.mp hx).resolve_left e,e⟩)
    exact ⟨_,mem_union.mpr (.inr gw),fun _ m => (mem_union.mp m).elim
      (fun k => (diff k gw).elim) (u _)⟩
  · intro x y z p q
    rcases mem_union.mp p with h|h <;> rcases mem_union.mp q with l|l
    · exact F.2 _ _ _ h l
    · exact (disj h l).elim
    · exact (disj l h).elim
    exact G.2 _ _ _ h l

def targets (t j g : ZFSet.{u}) :=
  ZFSet.sep (fun z => ∃ y ∈ insert t t, pair j (pair y z) ∈ g) t

theorem targets_iff :
    z ∈ targets t j g ↔ z ∈ t ∧ ∃ y ∈ insert t t, pair j (pair y z) ∈ g := mem_sep

theorem target_unique (W : Space M) (ht : t ∈ M)
    (legal : Legal C O M U F H t j p g) (hz : z ∈ t)
    (hx : x ∈ insert t t) (hy : y ∈ insert t t)
    (ex : pair j (pair x z) ∈ g) (ey : pair j (pair y z) ∈ g) : x = y := by
  have k := (legal _ (pair_mem_prod.mpr ⟨hx,hz⟩) ex).2 _ (pair_mem_prod.mpr ⟨hy,hz⟩) ey
  rcases mem_insert_iff.mp hx with rfl|m <;> rcases mem_insert_iff.mp hy with rfl|l
  · rfl
  · exact (((mixed_iff W ht l hz hz).2.mp k) rfl).elim
  · exact (((mixed_iff W ht m hz hz).1.mp k) rfl).elim
  exact ((two_images W ht m l hz hz).mp k).1.mpr rfl

def entryShape {A : Type (u+1)} {ctx : Env M A} {s l m d : A → ZFSet.{u}} (W : Space M)
    (hj : Slot ctx s) (hy : Slot ctx l) (hz : Slot ctx m) (hb : Slot ctx d) :
    Test ctx (fun v => d v = pair (s v) (pair (l v) (m v))) := by
  apply ((Test.pairIs W hy.up hz.up Slot.new).and (Test.pairIs W hj.up Slot.new hb.up)).ex.iff_of
  intro b h
  exact ⟨fun ⟨w,_,e,k⟩ => by dsimp only at e k; subst w; exact k,
    fun k => ⟨_,W.pairing (hy.inside h) (hz.inside h),rfl,k⟩⟩

theorem targets_small (W : Space M) (hn : n ∈ M) (ht : t ∈ M) (hj : j ∈ M)
    (sg : g ∈ support M n t j) (legal : Legal C O M U F H t j p g) :
    targets t j g ∈ M ∧ SmallIn M n (targets t j g) := by
  obtain ⟨_,gm,k,hk,o,below⟩ := short_iff.mp sg
  have tt := insert_mem W ht ht
  have v := (two gm hj).cons tt
  have tm : targets t j g ∈ M := sep_mem W ht v _ (Test.someIn W (parameter v 0)
    (markTest W (parameter v 2).up Slot.new input.up (parameter v 1).up))
  refine ⟨tm,k,hk,o,compose_injections W tm gm (W.down hn hk) ?_ below⟩
  let r := pairSep (fun z b => ∃ y ∈ insert t t, b = pair j (pair y z)) (targets t j g) g
  have rm : r ∈ M := relation W tm gm v _ (Test.someIn W (parameter v 0).up.up
    (entryShape W (parameter v 2).up.up.up Slot.new Slot.new.up.up Slot.new.up))
  refine ⟨_,rm,⟨rel_sub,?_⟩,?_⟩
  · intro z hz
    obtain ⟨zt,y,hy,e⟩ := targets_iff.mp hz
    refine ⟨_,rel_pair.mpr ⟨hz,e,_,hy,rfl⟩,?_⟩
    intro b hb
    obtain ⟨_,m,x,hx,rfl⟩ := rel_pair.mp hb
    rw [target_unique W ht legal zt hx hy m e]
  · intro x y z l h
    obtain ⟨_,_,_,_,k⟩ := rel_pair.mp l
    obtain ⟨_,_,_,_,e⟩ := rel_pair.mp h
    exact (pair_inj.mp (pair_inj.mp (k.symm.trans e)).2).2

end MixedBV.Ground.Relative.Native.Signed
end
