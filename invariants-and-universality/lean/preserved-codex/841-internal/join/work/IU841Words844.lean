import IU841Games844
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
open IU844 (Maps App Graph)
variable {i j k b Z D : M}


def AllRect (C T n s t : M) :=
  ∀ U, IU842.G T n U → ∀ x y, IU842.e x C → IU842.e y C →
    IU842.sub s x → IU842.sub t y → IU842.G U x y

def LevelCode (C W T n a : M) :=
  IU842.rel a (IU842.members W) (IU842.members W) ∧
  ∀ s t, IU842.G a s t ↔ IU842.e s W ∧ IU842.e t W ∧ AllRect C T n s t

theorem wordCodes844 (h : d.Inputs K) (T : M) :
    ∃ F, fn d.N (rel d.word d.word) F ∧
      ∀ n a s t, ap F n a → (ap a s t ↔ d.word s ∧ d.word t ∧ AllRect d.C T n s t) := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  obtain ⟨W,ew⟩ := wordSet h.zf
  have ty (a : M) (ra : IU842.rel a (IU842.members W) (IU842.members W)) :
      rel d.word d.word a := by
    intro p pa
    obtain ⟨x,y,xw,yw,o⟩ := ra p pa
    exact ⟨x,y,(ew _).mp xw,(ew _).mp yw,o⟩
  obtain ⟨F,ff,ef⟩ := z.assign d.w (LevelCode d.C W T) (by fm) (rel d.word d.word) (by
    intro n _
    obtain ⟨a,ra,ea⟩ := z.relSet W W (AllRect d.C T n) (by fm)
    refine ⟨a,⟨ra,ea⟩,?_⟩
    rintro b ⟨rb,eb⟩
    exact graphExt h.zf (ty _ rb) (ty _ ra) (fun _ _ => (eb _ _).trans (ea _ _).symm))
    (fun _ a _ e => ty _ e.1)
  refine ⟨F,fn842.mp ff,?_⟩
  intro n a s t na
  exact (((ef _ _).mp na).2.2 s t).trans
    (and_congr (ew _) (and_congr (ew _) Iff.rfl))

theorem decodeOpen844 (h : d.Inputs K) (ht : IU844.Test d.w d.C L T)
    {i U a : M} (iu : ap T i U)
    (ea : ∀ s t, ap a s t ↔ d.word s ∧ d.word t ∧ AllRect d.C T i s t)
    (xc : E x d.C) (yc : E y d.C) : Data.rect a x y ↔ ap U x y := by
  obtain ⟨_,_,gt,lev⟩ := ht
  constructor
  · rintro ⟨s,t,st,sx,ty⟩
    exact ((ea _ _).mp st).2.2 U iu x y xc yc sx ty
  · intro xy
    obtain ⟨i',j',ni,nj,nb⟩ := (lev _ _ (gt.domain iu) iu).1.2 _ _ xc yc xy
    obtain ⟨s,fs,sx⟩ := wordPrefix h xc ni
    obtain ⟨t,ft,ty⟩ := wordPrefix h yc nj
    refine ⟨s,t,(ea _ _).mpr ⟨⟨i',ni,fs⟩,⟨j',nj,ft⟩,?_⟩,sx,ty⟩
    intro V iv r u rc uc sr tu
    obtain rfl := gt.unique iv iu
    exact nb _ _ rc uc ((word844 h xc fs sx rc).mp sr) ((word844 h yc ft ty uc).mp tu)
end
end IU841.Link
