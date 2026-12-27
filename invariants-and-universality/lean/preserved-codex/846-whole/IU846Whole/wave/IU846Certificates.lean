import IU846Stable

/-! A stopping certificate includes a witness run and guarantees that
other runs on extensions of the oracle word cannot disagree. This avoids
assuming programs are total on any neighborhood of their oracle. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU822Internal (app)
open IU822Internal.DiagProb
namespace IU846.Machine
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K n k m e t x s w v r g : M} {z : d.ZF}

def certificate (z : d.ZF) (e s v : M) :=
  (∃ u f, E u d.C ∧ sub v u ∧ traced z u e f ∧ sub s f) ∧
  ∀ u, E u d.C → sub v u → ∀ j b, ap s j b → safe z e j b u

theorem prefixControl (h : d.Inputs K) (tc : E t d.C) (xc : E x d.C)
    (ne : d.N e) (tx : traced h.zf t e x) (nk : d.N k) :
    ∃ s v, fn (el k) (el d.b) s ∧ d.word v ∧ sub s x ∧ sub v t ∧
      certificate h.zf e s v := by
  have : Nonempty M := ⟨d.z⟩
  have st := stableProgram h.zf ((binary822 h _).mpr tc) ne tx
  let R (j u : M) := ∀ b, ap x j b → safe h.zf e j b u
  have ir : internal₂ R := by
    intro α l a cl ca
    tfm <;> first | (cases cl <;> solveCoords) | (cases ca <;> solveCoords)
  have all : near d t (fun u => ∀ j, E j k → R j u) := by
    apply near.all h.zf nk R ir
    intro j jk
    have fx := (h.cantor _).mp xc
    obtain ⟨b,⟨_,xb⟩,_⟩ := fx.2 j (natSub h.zf nk _ jk)
    apply (st.2 j b ((app822 _ _ _).mpr xb)).mono
    exact fun _ _ safeB _ xb' => apUnique fx xb xb' ▸ safeB
  obtain ⟨m,nm,go⟩ := all
  obtain ⟨v,fv,vt⟩ := wordPrefix h tc nm
  obtain ⟨s,fs,sx⟩ := wordPrefix h xc nk
  refine ⟨s,v,fs,⟨m,nm,fv⟩,sx,vt,⟨t,x,tc,vt,tx,sx⟩,?_⟩
  intro u uc vu j b sb
  exact go u uc ((prefixAgrees h tc fv vt uc).mp vu) j
    (apTyped fs.1 sb).1 b (apSub sx sb)

theorem shortenWord (h : d.Inputs K) (tc : E t d.C)
    (fs : fn (el k) (el d.b) s) (fv : fn (el m) (el d.b) v)
    (st : sub s t) (vt : sub v t) (km : sub k m) : sub s v := by
  apply (zf842 h.zf).relSub fs.1
  intro j b sb
  obtain ⟨a,⟨_,va⟩,_⟩ := fv.2 j (km _ (apTyped fs.1 sb).1)
  exact apUnique ((h.cantor _).mp tc) (apSub vt va) (apSub st sb) ▸ va

theorem comparableWords (h : d.Inputs K) (tc : E t d.C) (ws : d.word s) (wv : d.word v)
    (st : sub s t) (vt : sub v t) : sub s v ∨ sub v s := by
  obtain ⟨k,nk,fs⟩ := ws
  obtain ⟨m,nm,fv⟩ := wv
  rcases (zf842 h.zf).tri nk nm with a|rfl|b
  · exact .inl (shortenWord h tc fs fv st vt ((zf842 h.zf).transNat nm _ a))
  · exact .inl (shortenWord h tc fs fv st vt (subRefl _))
  · exact .inr (shortenWord h tc fv fs vt st ((zf842 h.zf).transNat nk _ b))

theorem certificate.compatible (cs : certificate z e s v) (cr : certificate z e r w)
    (vw : sub v w) (j b a : M) (sb : ap s j b) (ra : ap r j a) : b = a := by
  obtain ⟨u,f,uc,wu,ef,rf⟩ := cr.1
  exact cs.2 u uc (subTrans vw wu) j b sb f ef a ((app822 _ _ _).mpr (apSub rf ra))

def paid (z : d.ZF) (t e s : M) :=
  ∃ v, d.word v ∧ sub v t ∧ certificate z e s v

theorem paid.agree (h : d.Inputs K) (tc : E t d.C)
    (ps : paid h.zf t e s) (pr : paid h.zf t e r)
    (j b a : M) (sb : ap s j b) (ra : ap r j a) : b = a := by
  obtain ⟨v,wv,vt,cs⟩ := ps
  obtain ⟨w,ww,wt,cr⟩ := pr
  rcases comparableWords h tc wv ww vt wt with vw|wv
  · exact cs.compatible cr vw _ _ _ sb ra
  · exact (cr.compatible cs wv _ _ _ ra sb).symm

theorem paid.sub (h : d.Inputs K) (tc : E t d.C)
    (ps : paid h.zf t e s) (pr : paid h.zf t e r)
    (fs : fn (el k) (el d.b) s) (fr : fn (el n) (el d.b) r) (kn : IU841.sub k n) :
    IU841.sub s r := by
  apply (zf842 h.zf).relSub fs.1
  intro j b sb
  obtain ⟨a,⟨_,ra⟩,_⟩ := fr.2 j (kn _ (apTyped fs.1 sb).1)
  exact paid.agree h tc pr ps _ _ _ ra sb ▸ ra

end IU846.Machine
