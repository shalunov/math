import Cert224
open IU16410 IU823FO IU821FO Classical
noncomputable section
namespace Joined224
universe u
set_option maxHeartbeats 4200000
set_option maxRecDepth 6000
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open IU221FO IU222FO IU222FO.Dyadic
variable {I G a e J H b d T U f K L r : M.obj}
open IU823FO.Machine
variable {x y W r₀ : Real M} {o g h p q : Fn M} {j : M.obj} {m n w i : N M}
variable {F P : M.obj} {l k : N M}

variable {v t : N M}

theorem certificate_exists (a : Inside g) (l : m ≤ n)
    (big : pow n < stretch (size (Vote W m g i v n) n) k) :
    ∃ t, Certificate W m k g i v n t := by
  obtain ⟨z,f⟩ := size_card (voteD a W m i v n) n
  let N₀ := size (Vote W m g i v n) n
  let t := tab N₀ (val M z)
  have eq (j) (h : j < N₀) : wordAtIndex n t j = val M z j := by
    rw [wordAtIndex,look_tab (fnVal M z) h]
    obtain ⟨r,u,_⟩ := f.has h
    exact (lev_round ⟨r,u⟩).symm
  refine ⟨t,l,by rw [lo_tab]; exact big,fun j h => ?_⟩
  rw [lo_tab] at h
  constructor
  · rw [look_tab (fnVal M z) h]
    obtain ⟨r,u,hv⟩ := f.has h
    rw [u]
    exact voteL l _ _ _ _ r _ (agreeCyl (unword_cyl _)) hv
  intro b e u
  have q := trans e h
  rw [eq j h,eq b q] at u
  exact ne_of_lt e (f.1 _ _ q h u.symm)

theorem certificate_big (a : Inside g) (h : Certificate W m k g i v n t) :
    pow n < stretch (size (Vote W m g i v n) n) k := by
  let R := fun w => ∃ j, j < lo t ∧ wordAtIndex n t j = w
  have e : Lists R (lo t) (wordAtIndex n t) := by
    refine ⟨fun j b u l p => ?_,fun _ => Iff.rfl⟩
    rcases total b j with (e|e)|e
    · exact e.symm
    · exact ((h.2.2 j u).2 b e p).elim
    exact ((h.2.2 b l).2 j e p.symm).elim
  have c : Card R (lo t) := e.card (graph_exists (cylD
    (unwordD ((Num.const t).look (Num.norm (V.root M)))) (Num.const n)))
  apply tll h.2.1 (stretch_mono k (c.subset (size_card (voteD a _ _ _ _ _) n) ?_))
  rintro _ ⟨j,l,rfl⟩
  exact ⟨_,rfl,(h.2.2 j l).1⟩

/-- Internal positive-measure cone theorem. The computation may hardcode the
    finite dictionary and threshold but never has oracle access to W. -/
theorem effective_cone (a : Large W k)
    (s : ∀ r, ¬OpenAt W 0 r → Evaluated (join y r) x i) : TLe x y := by
  obtain ⟨g,c,u⟩ := simulate a s
  obtain ⟨m,q⟩ := near_stage W 0 k
  let P := fun i z => Certificate W m k g i (lo z) (lo (hi z)) (hi (hi z))
  have h (i) : ∃ z, P i z := by
    obtain ⟨n,l,b⟩ := enough c.1 a u m i
    obtain ⟨t,t₀⟩ := certificate_exists c.1 l b
    exact ⟨cp (bit x i) (cp n t),by simp only [P,lo_cp,hi_cp]; exact t₀⟩
  obtain ⟨f,v,d⟩ := checks_find (P:=P) (cert_check W m k c) h
  exact v.left.cong fun i => vote_correct c.1 u q (d i).1 (certificate_big c.1 (d i))

theorem legal_of_common (ad : AD M) (z : ZeroOne M) (c : Common M b j x) :
    TLe x (IU222FO.row M b j) := by
  obtain ⟨_,_,_,a,s⟩ := uniform_program ad z c
  exact effective_cone a s

end Joined224
