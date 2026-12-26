import IU841Words844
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


structure CoinTrace (h : d.Inputs K) (L m : M) : Prop where
  fair : d.fair L
  law : IU842.law d.z d.w d.bor m
  matchAt : ∀ A x b, ap L A x → ap m A b → matchCut d x b

theorem coinTrace (h : d.Inputs K) (hl : d.fair L) : ∃ m, CoinTrace h L m := by
  have z := zf842 h.zf
  obtain ⟨r,cr⟩ := toCuts h (allNamed h.zf d.C) hl.1.1.1
  have lr := (cr.law h (z.fullField _)).mp hl.1.1
  obtain ⟨f,ff,ef⟩ := z.idGraph (Y := IU842.members d.C) (IU842.named.ofSet d.C)
    (fun _ e => e)
  have inv (A : M) (ba : d.bor A) : IU842.inverseImage f A A := by
    intro i
    exact ⟨fun ia => ⟨i,(ef _ _).mpr ⟨ba.1 i ia,rfl⟩,ia⟩,fun ⟨_,ij,ja⟩ =>
      ((ef _ _).mp ij).2.symm ▸ ja⟩
  have bz : d.bor d.z := open844 h
    ⟨fun _ e => (z.empty _ e).elim,fun _ e => (z.empty _ e).elim⟩
  obtain ⟨m,lm,tr⟩ := mapLaw h.zf (z.fullField d.C) (nativeBor h).1 (fn842.mp ff.1)
    (fun A ba => ⟨A,inv A ba,ba.1⟩) bz lr
  exact ⟨m,hl,lm,fun A _ _ ax ab =>
    have ba := (lm.1.typed ab).1
    cr.matchAt ax ((tr _ _ _ ba (inv A ba)).mp ab)⟩

theorem CoinTrace.forward (a : CoinTrace h L m) (ba : d.bor A) (ax : ap L A x)
    (xb : matchCut d x b) : ap m A b := by
  obtain ⟨u,au⟩ := a.law.1.val ba
  exact (matchExists h (apTyped a.fair.1.1.1.1 ax).2).unique (a.matchAt _ _ _ ax au) xb ▸ au

theorem CoinTrace.cyl (a : CoinTrace h L m) (n : NatI h.zf) (xc : E x d.C) :
    ∃ A, IU844.Cylinder d.C x n.val A ∧ ap m A (grid h n 1).val := by
  obtain ⟨s,fs,sx⟩ := wordPrefix h xc n.nat
  obtain ⟨A,u,ca,au,eps⟩ := a.fair.2 _ _ n.nat fs
  refine ⟨A,?_,a.forward (open844 h (cylOpen844 h n.nat fs ca)) au (epsMatch h n eps)⟩
  exact fun t => (ca _).trans (and_congr_right fun tc => word844 h xc fs sx tc)

theorem CoinTrace.unit (a : CoinTrace h L m) : ap m d.C (1 : Money h.zf).val :=
  a.forward (nativeBor h).2.full a.fair.1.2 (matchOne h Mass.isOne)

theorem hitsSection844 (h : d.Inputs K) (ht : IU844.Test d.w d.C m T)
    (ff : fn d.N (rel d.word d.word) F)
    (ef : ∀ n a s t, ap F n a → (ap a s t ↔ d.word s ∧ d.word t ∧ AllRect d.C T n s t))
    (xc : E x d.C) : ∃ A, IU844.SectionSet d.C T x A ∧
      ∀ y, d.hit F x y ↔ ∃ t, E t A ∧ ap d.q t y := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf842 h.zf
  obtain ⟨A,ea⟩ := z.sep d.C (fun t => ∀ n U, IU842.G T n U → IU842.G U x t) (by fm)
  refine ⟨A,ea,?_⟩
  intro y
  obtain ⟨I,ei,gt,lev⟩ := ht
  have ht : IU844.Test d.w d.C m T := ⟨I,ei,gt,lev⟩
  constructor
  · rintro ⟨t,ty,all⟩
    have tc := (apTyped h.quotientMap.1 ty).1
    refine ⟨t,(ea _).mpr ⟨tc,?_⟩,ty⟩
    intro n U nu
    obtain ⟨nn,u,un⟩ := (ei _).mp (gt.domain nu)
    obtain ⟨a,⟨_,na⟩,_⟩ := ff.2 _ nn
    exact (decodeOpen844 h ht nu (fun _ _ => ef _ _ _ _ na) xc tc).mp
      (all _ _ na (z.neZero un))
  · rintro ⟨t,ta,ty⟩
    obtain ⟨tc,all⟩ := (ea _).mp ta
    refine ⟨t,ty,?_⟩
    intro n a na nz
    have nn := (apTyped ff.1 na).1
    have ne : IU844.InhabitedSet n := by
      by_contra no
      exact nz (h.zf.ext _ _ fun i => iff_of_false (fun e => no ⟨i,e⟩) (z.empty i))
    obtain ⟨U,nu⟩ := gt.total ((ei _).mpr ⟨nn,ne⟩)
    exact (decodeOpen844 h ht nu (fun _ _ => ef _ _ _ _ na) xc tc).mpr (all _ _ nu)
end
end IU841.Link
