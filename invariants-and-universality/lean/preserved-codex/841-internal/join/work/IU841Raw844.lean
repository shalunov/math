import IU841Budget844
import IU844LawBridge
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


theorem fair844 (a : CoinTrace h L m) : IU844.Fair d.w d.C m := by
  have z := bridge844 h.zf
  obtain ⟨B,bb⟩ := (nativeBor h).1
  have bor := borel844 h bb
  refine ⟨⟨⟨B,bor,(z.law (P := d.bor) bor.1 bb).mpr a.law⟩,
    (1 : Money h.zf).val,a.unit,(z.unit (z.real.mpr (1 : Money h.zf).ok)).mpr Mass.isOne⟩,?_⟩
  intro i x ni xc
  obtain ⟨A,ca,ax⟩ := a.cyl ⟨i,ni⟩ xc
  exact ⟨A,_,ca,ax,dyadic844 h ⟨i,ni⟩⟩

theorem test844 (a : CoinTrace h L m) (ht : IU844.Test d.w d.C m T)
    (ff : fn d.N (rel d.word d.word) F)
    (ef : ∀ n a s t, ap F n a → (ap a s t ↔ d.word s ∧ d.word t ∧ AllRect d.C T n s t)) :
    d.test L F := by
  have z := bridge844 h.zf
  refine ⟨ff,?_⟩
  intro n A y na nz yc
  let i : NatI h.zf := ⟨n,(apTyped ff.1 na).1⟩
  obtain ⟨I,ei,gt,lt⟩ := ht
  have ni := (ei _).mpr ⟨i.nat,z.nonempty.mpr nz⟩
  obtain ⟨U,nu⟩ := gt.total ni
  have lev := lt _ _ ni nu
  obtain ⟨H,b,d',hor,hb,dy,bd⟩ := lev.2 _ yc
  obtain ⟨x,⟨_,hx⟩,_⟩ := a.fair.1.1.1.2 _ (apTyped a.law.1.1 hb).1.1
  have e := dy.unique (dyadic844 h i) z.zf z.hw
  obtain ⟨v,mv,_⟩ := matchBack h (grid h i 1).ok
  refine ⟨x,v,⟨H,?_,hx⟩,epsGrid h i mv,(matchOrder h (a.matchAt _ _ _ hx hb) mv).mpr
    (by rw [← e]; exact bd)⟩
  intro t
  exact (hor t).trans (and_congr_right fun tc => (decodeOpen844 h
    ⟨I,ei,gt,lt⟩ nu (fun _ _ => ef _ _ _ _ na) tc yc).symm)

theorem rawZero844 (a : CoinTrace h L m) (ct : Coupled d (allY d.Y) R r)
    (no : d.noHit L R) : IU844.RawZero d.w d.C m d.q r := by
  intro T ht
  obtain ⟨F,ff,ef⟩ := wordCodes844 h T
  obtain ⟨E',be,ez,off⟩ := no F (test844 a ht ff ef)
  refine ⟨E',⟨d.z,a.forward be ez (matchZero h),(zf842 h.zf).empty⟩,?_⟩
  intro x xc xe
  obtain ⟨A,sa,ea⟩ := hitsSection844 h ht ff ef xc
  obtain ⟨B,bb,bz⟩ := off x xc xe
  exact ⟨A,sa,B,(fun y => (bb _).trans (ea y)),d.z,ct.forward h bz (matchZero h),
    (zf842 h.zf).empty⟩
end
end IU841.Link
