import IU846Martin

/-! Replace each member of a coded meager cover by its closure.
The complementary opens are coded simultaneously by one binary tape.
No choice of a sequence of arbitrary sets of reals is involved. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU822Internal IU822Internal.Oracle IU822Internal.DiagProb
open IU842 (allY)
namespace IU846.Laws
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K g F B w i x s : M}

def basicHit (d : Data M) (g w i x : M) :=
  ∃ s k p, d.word s ∧ ap g s k ∧ pairCode i k p ∧ ap w p d.o ∧ IU841.sub s x

def openCode (d : Data M) (g w i U : M) :=
  spec U (fun x => E x d.C ∧ basicHit d g w i x)

def covering (d : Data M) (g w : M) :=
  ∀ i, d.N i → ∃ U, openCode d g w i U ∧ denseOpen U

def allOpen (d : Data M) (g w x : M) :=
  ∀ i, d.N i → basicHit d g w i x

def avoids (F i s : M) := ∀ A y, ap F i A → E y A → ¬ IU841.sub s y

theorem codeAvoids (h : d.Inputs K) (ig : IU842.inj g (IU842.hist d.w) (IU842.N d.w))
    (F : M) : ∃ w, E w d.C ∧ ∀ i x, d.N i → (basicHit d g w i x ↔
      ∃ s, d.word s ∧ IU841.sub s x ∧ avoids F i s) := by
  have : Nonempty M := ⟨d.z⟩
  let R (p : M) := ∃ j k s, pairCode j k p ∧ ap g s k ∧ avoids F j s
  obtain ⟨w,wc,e⟩ := Dense.bitTape h R (by lfm)
  refine ⟨w,wc,fun i x ni => ⟨?_,?_⟩⟩
  · rintro ⟨s,k,p,ws,sk,pr,wo,sx⟩
    obtain ⟨j,l,u,pr',ul,a⟩ := (e _ ((nat822 h.zf _).mp pr.2.2.1)).mp wo
    obtain ⟨rfl,rfl⟩ := pairCode.inj (zf822 h.zf) pr pr'
    obtain rfl := ig.2 _ _ _ sk ul
    exact ⟨_,ws,sx,a⟩
  rintro ⟨s,ws,sx,a⟩
  obtain ⟨k,sk,_⟩ := ig.1.2 s (wordHist h.zf ws)
  obtain ⟨p,pr⟩ := pairCode_total (zf822 h.zf)
    ((nat822 h.zf _).mpr ni) ((nat822 h.zf _).mpr (ig.1.typed sk).2)
  exact ⟨s,k,p,ws,sk,pr,(e _ ((nat822 h.zf _).mp pr.2.2.1)).mpr ⟨i,k,s,pr,sk,a⟩,sx⟩

theorem codeResidual (h : d.Inputs K) (ig : IU842.inj g (IU842.hist d.w) (IU842.N d.w))
    (cb : comeager B) :
    ∃ w, E w d.C ∧ covering d g w ∧ ∀ x, E x d.C → allOpen d g w x → E x B := by
  have : Nonempty M := ⟨d.z⟩
  obtain ⟨_,F,D,⟨W,ow,gf⟩,nd,cov⟩ := cb
  obtain rfl := zf_omega_unique (zf822 h.zf) ow (omega822 h.zf)
  obtain ⟨w,wc,e⟩ := codeAvoids h ig F
  refine ⟨w,wc,?_,?_⟩
  · intro i ni
    obtain ⟨U,eu⟩ := (zf842 h.zf).sep d.C (basicHit d g w i) (by lfm)
    have read (r : M) : mem r U ↔ E r d.C ∧ ∃ s, d.word s ∧ IU841.sub s r ∧ avoids F i s :=
      (memDef r U).trans ((eu _).trans (and_congr_right fun _ => e i _ ni))
    refine ⟨U,eu,⟨fun r ru => (binary822 h _).mpr ((read _).mp ru).1,?_⟩,?_⟩
    · intro r ru
      obtain ⟨rc,s,⟨n,nn,fs⟩,sr,a⟩ := (read _).mp ru
      refine ⟨n,(nat822 h.zf _).mpr nn,?_⟩
      intro y by' yr
      have yc := (binary822 h _).mp by'
      exact (read _).mpr ⟨yc,s,⟨n,nn,fs⟩,(prefixAgrees h rc fs sr yc).mpr yr,a⟩
    intro r n br nn
    obtain ⟨A,ia,_⟩ := gf.2 i ((memDef _ _).mpr ni)
    obtain ⟨x,m,bx,nm,nm',xr,gap⟩ := (nd i _ ((nat822 h.zf _).mpr ni) ia).2 r n br nn
    have xc := (binary822 h _).mp bx
    have mn := (nat822 h.zf _).mp nm
    obtain ⟨s,fs,sx⟩ := wordPrefix h xc mn
    have miss : avoids F i s := by
      intro C y ic yc sy
      obtain rfl := app_unique gf ia ((app822 _ _ _).mpr ic)
      have yA := (memDef _ _).mpr yc
      exact gap y yA ((prefixAgrees h xc fs sx
        ((binary822 h _).mp ((nd i _ ((nat822 h.zf _).mpr ni) ia).1 y yA))).mp sy)
    refine ⟨x,m,bx,nm,nm',xr,?_⟩
    intro y by' yx
    have yc := (binary822 h _).mp by'
    exact (read _).mpr ⟨yc,_,⟨_,mn,fs⟩,(prefixAgrees h xc fs sx yc).mpr yx,miss⟩
  intro x xc r
  by_contra fail
  obtain ⟨i,A,ni,ia,xa⟩ := cov x ((binary822 h _).mpr xc) (mt (memDef _ _).mp fail)
  have n := (nat822 h.zf _).mp ni
  obtain ⟨s,_,sx,a⟩ := (e _ _ n).mp (r i n)
  exact a _ _ ((app822 _ _ _).mp ia) ((memDef _ _).mp xa) sx

end IU846.Laws
