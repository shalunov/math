import IU841JointSum
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU842 (NN Mass Q)
noncomputable section
variable {x y r : M}


open IU842 (allY)
variable {f g s X L m a : M}

open Data (layer)
variable {h : d.Inputs K} {n : NatI h.zf} {u v : NatI h.zf → Money h.zf}

open IU842 (mass)
variable {T A B : M}
variable {P p t U V W J R : M}
variable {F : M}


theorem sectionSeries (h : d.Inputs K) (c : Coordinates d P p t)
    (ll : d.raw L) (lr : d.raw R) (ff : fn d.N (allY P) F) :
    ∃ T, fn d.N (fn (el d.C) d.num) T ∧
      ∀ i U f, ap F i U → ap T i f → ReadsSections d p t R U f := by
  let B (i f : M) := ∃ U, ap F i U ∧ ReadsSections d p t R U f
  have db : Binary B := by
    intro α i f hi hf
    apply Form.ex
    exact Form.both (Form.apDef (Form.param _) (Form.liftV hi) (Form.varAt _))
      (sectionsBinary d p t R (Form.varAt _) (Form.liftV hf))
  obtain ⟨T,ft,et⟩ := collect h.zf d.w (fn (el d.C) d.num) B db (by
    intro i ni
    obtain ⟨U,⟨_,iu⟩,_⟩ := ff.2 _ ni
    obtain ⟨_,f,af,ef,_⟩ := jointExists h c ll lr U
    refine ⟨f,⟨U,iu,af,ef⟩,?_⟩
    rintro g ⟨V,iv,eg⟩
    obtain rfl := apUnique ff iv iu
    exact eg.unique h.zf ⟨af,ef⟩)
    (fun _ _ _ ⟨_,_,ef⟩ => ef.1)
  refine ⟨T,ft,?_⟩
  intro i U f iu tif
  obtain ⟨_,V,iv,ev⟩ := (et _ _).mp tif
  obtain rfl := apUnique ff iv iu
  exact ev

theorem risingSections (h : d.Inputs K) (c : Coordinates d P p t)
    (lr : d.raw R) (ff : fn d.N (allY P) F)
    (gr : IU842.growing F) (un : IU842.unionSeq d.w F W)
    (eg : ReadsSections d p t R W g) (ft : fn d.N (fn (el d.C) d.num) T)
    (ts : ∀ i U f, ap F i U → ap T i f → ReadsSections d p t R U f) :
    Rises h d.C T g := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  refine ⟨eg.1,ft,?_,?_⟩
  · intro i j f s ij tif tjs
    obtain ⟨U,⟨_,iu⟩,_⟩ := ff.2 _ (apTyped ft.1 tif).1
    obtain ⟨V,⟨_,jv⟩,_⟩ := ff.2 _ (apTyped ft.1 tjs).1
    exact readsMono h lr (gr _ _ _ _ ij iu jv) (ts _ _ _ iu tif) (ts _ _ _ jv tjs)
  intro x a b e xa ab bound
  have xc := (apTyped eg.1.1 xa).1
  obtain ⟨D,dd,da⟩ := (eg.2 _ _ xc).mp xa
  obtain ⟨m,cm⟩ := toCuts h (allNamed h.zf d.C) lr.1
  have lm := (cm.law h (z.fullField d.C)).mp lr
  let B (i A : M) := ∃ U, IU842.G F i U ∧ ∀ y, IU842.e y A ↔ across p t U x y
  obtain ⟨S,fs,es⟩ := z.assign d.w B (by fm) (allY d.C) (by
    intro i ni
    obtain ⟨U,⟨_,iu⟩,_⟩ := ff.2 _ ni
    obtain ⟨f,⟨af,tif⟩,_⟩ := ft.2 _ ni
    obtain ⟨y,⟨_,xy⟩,_⟩ := af.2 _ xc
    obtain ⟨A,aa,_⟩ := ((ts _ _ _ iu tif).2 _ _ xc).mp xy
    refine ⟨A,⟨U,iu,aa⟩,?_⟩
    rintro E' ⟨V,iv,ev⟩
    obtain rfl := apUnique ff iv iu
    exact h.zf.unique ev aa)
    (fun _ _ _ ⟨_,_,aa⟩ _ k => by
      obtain ⟨_,_,_,wy⟩ := (aa _).mp k
      exact (apTyped c.snd.1 wy).2)
  have readS (i A : M) (ia : ap S i A) : B i A := ((es _ _).mp ia).2
  have eq : mass z m D = b := Mass.ext ((matchExists h (apTyped lr.1.1 da).2).unique
      (cutMassAt h cm lm da) ab)
  rw [← eq]
  apply z.limitLe lm fs _ _ (apTyped lr.1.1 da).1
  · intro i A ia
    obtain ⟨U,iu,aa⟩ := readS _ _ ia
    obtain ⟨f,⟨af,tif⟩,_⟩ := ft.2 _ (fs.typed ia).1
    obtain ⟨y,⟨_,xy⟩,_⟩ := af.2 _ xc
    obtain ⟨A',ea,ay⟩ := ((ts _ _ _ iu tif).2 _ _ xc).mp xy
    obtain rfl := h.zf.unique aa ea
    exact bound _ _ _ _ tif xy (cutMassAt h cm lm ay)
  · intro y
    refine (dd y).trans ?_
    constructor
    · rintro ⟨w,ww,wp,wt⟩
      obtain ⟨i,U,ni,iu,wu⟩ := (un _).mp ww
      obtain ⟨A,ia⟩ := fs.val ni
      obtain ⟨V,iv,aa⟩ := readS _ _ ia
      obtain rfl := apUnique ff iv iu
      exact ⟨i,A,ni,ia,(aa _).mpr ⟨w,wu,wp,wt⟩⟩
    · rintro ⟨i,A,ni,ia,ya⟩
      obtain ⟨U,iu,aa⟩ := readS _ _ ia
      obtain ⟨w,wu,wp,wt⟩ := (aa _).mp ya
      exact ⟨w,(un _).mpr ⟨i,U,ni,iu,wu⟩,wp,wt⟩
  · intro i j A B' ij ia jb y ya
    obtain ⟨U,iu,aa⟩ := readS _ _ ia
    obtain ⟨V,jv,bb⟩ := readS _ _ jb
    obtain ⟨w,wu,wp,wt⟩ := (aa _).mp ya
    exact (bb _).mpr ⟨w,gr _ _ _ _ ij iu jv _ wu,wp,wt⟩
end
end IU841.Link
