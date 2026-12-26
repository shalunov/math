import IU844Words

namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {w c H F code o z b U V x y i j k t coin : M}
set_option maxHeartbeats 22500000
set_option maxRecDepth 5400

def Accept (w code o s t : M) : Prop :=
  ∃ n u j, n ∈ᵐ w ∧ Maps u n w ∧ PrefixEq u t n ∧ App code u j ∧ App s j o

def Name (w c H code o k U : M) : Prop :=
  ∃ s, s ∈ᵐ H ∧ App code s k ∧ ∀ t, t ∈ᵐ U ↔ t ∈ᵐ c ∧ Accept w code o s t

theorem FO.accept (w code o : M) : Internal₂ (Accept w code o) := by
  intro α x y hx hy
  unfold Accept
  repeat' first | apply FO.maps | apply FO.pref | in_step

theorem FO.name (w c H code o : M) : Internal₂ (Name w c H code o) := by
  intro α x y hx hy
  unfold Name
  repeat' first | apply FO.accept | in_step

theorem Name.unique (h : Name w c H code o k U) (h' : Name w c H code o k V)
    (zf : ZF M) (inj : InjectiveGraph code) : U = V := by
  obtain ⟨s,_,cs,hs⟩ := h
  obtain ⟨t,_,ct,ht⟩ := h'
  obtain rfl := inj s t k cs ct
  exact zf.ext U V fun x => (hs x).trans (ht x).symm

theorem Clopen.number (cl : Clopen w c U) (zf : ZF M) (hw : Omega w)
    (hc : Cantor w c) (hf : Fair w c coin) (hist : Histories w H)
    (mc : Maps code H w) (inj : InjectiveGraph code) (ez : EmptySet z) (so : Succ z o) :
    ∃ k, k ∈ᵐ w ∧ Name w c H code o k U := by
  obtain ⟨n,hn,un⟩ := cl.uniform zf hw hc
  obtain ⟨bits,b2,fspace⟩ := hc
  obtain ⟨d,hd,bound⟩ := hf.wordBound zf hw hn b2 hist mc
  let R := fun i => ∃ u t, Maps u n bits ∧ App code u i ∧ t ∈ᵐ U ∧ PrefixEq u t n
  obtain ⟨X,hX⟩ := zf.sep R d (by
    unfold R
    repeat' first | apply FO.maps | apply FO.pref | in_step)
  obtain ⟨two,sb,tw⟩ := hw.1.2 o (zf.smem hw (zf.zmem hw ez) so)
  obtain ⟨s,⟨ms,read⟩,_⟩ := zf.marked d X so sb
  have sh := (hist s).2 ⟨d,hd,ms.widen (zf.natSub hw tw)⟩
  obtain ⟨k,hk⟩ := mc.1.total sh
  refine ⟨k,mc.2 s k sh hk,s,sh,hk,fun t => ⟨?_,?_⟩⟩
  · intro ht
    have tc := cl.1.1 t ht
    obtain ⟨u,mu,eq⟩ := zf.initial ((fspace t).1 tc) (zf.natSub hw hn)
    have mu' := mu.widen (b2.sub zf hw)
    obtain ⟨i,hi⟩ := mc.1.total ((hist u).2 ⟨n,hn,mu'⟩)
    have id' := bound u i mu hi
    exact ⟨tc,n,u,i,hn,mu',eq,hi,(read i id').1.mp
      ((hX i).2 ⟨id',u,t,mu,hi,ht,eq⟩)⟩
  · rintro ⟨tc,m,v,j,_,mv,ev,jv,js⟩
    have jx := (read j (ms.1.domain js)).1.mpr js
    obtain ⟨_,u,x,mu,ju,xu,ex⟩ := (hX j).1 jx
    obtain rfl := inj u v j ju jv
    obtain rfl := zf.extSub (mu.1.sameDomain mv.1) (mv.1.sameDomain mu.1)
    exact un x t (cl.1.1 x xu) tc (ex.symm.trans ev) xu

theorem ZF.leastGraph (zf : ZF M) (hw : Omega w) {R : M → M → Prop}
    (d : Internal₂ R) (B : M) (tot : ∀ i, i ∈ᵐ B → ∃ k, k ∈ᵐ w ∧ R i k) :
    ∃ f, Maps f B w ∧ ∀ i k, App f i k → R i k := by
  let G := fun i k => k ∈ᵐ w ∧ R i k ∧ ∀ l, l ∈ᵐ w → R i l → Sub k l
  have dg : Internal₂ G := by
    intro α x y hx hy
    unfold G Sub
    repeat' first | apply d | in_step
  have tg : ∀ i, i ∈ᵐ B → ∃! k, G i k := by
    intro i hi
    obtain ⟨X,hX⟩ := zf.sep (R i) w (d (FO.const _) (FO.proj _))
    obtain ⟨j,hj⟩ := tot i hi
    obtain ⟨k,hk,mi⟩ := zf.minimum hw (s := X) (fun l hl => ((hX l).1 hl).1)
      ⟨j,(hX j).2 hj⟩
    obtain ⟨kw,rk⟩ := (hX k).1 hk
    refine ⟨k,⟨kw,rk,fun l hl rl => mi l ((hX l).2 ⟨hl,rl⟩)⟩,?_⟩
    rintro l ⟨lw,rl,ml⟩
    exact zf.extSub (ml k kw rk) (mi l ((hX l).2 ⟨lw,rl⟩))
  obtain ⟨f,hf,g⟩ := zf.graphOf G B dg tg
  exact ⟨f,⟨hf,fun i k _ hk => ((g i k).1 hk).2.1⟩,
    fun i k hk => ((g i k).1 hk).2.2.1⟩

end IU844
