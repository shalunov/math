import IU846Baire

/-! A Turing degree has an internally countable fiber. The enumerating
injection is obtained from least witnesses to the existing closure,
without assuming any computability enumeration or a prior. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU822Internal IU822Internal.DiagProb
namespace IU846
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K t x y i : M}

structure DegreeSpace (d : Data M) : Prop where
  zf : d.ZF
  ad : d.AD
  cantor : spec d.C (fn d.N (el d.b))
  zero : d.num d.O
  zeroDigits : ∀ n, d.N n → ap d.O n d.z
  unitCode : d.eps d.z d.I
  quotientMap : fn (el d.C) (el d.Y) d.q
  degrees : ∀ y, E y d.Y → degree y
  quotient : DegreeMap d

theorem DegreeSpace.binary (h : DegreeSpace d) (t : M) : IU822Internal.binary t ↔ E t d.C := by
  constructor
  · rintro ⟨w,T,ow,bt,g⟩
    obtain rfl := zf_omega_unique (zf822 h.zf) ow (omega822 h.zf)
    have e := h.zf.ext T d.b fun i => (memDef _ _).symm.trans ((bt i).trans
      (((bit822 h.zf i).symm).trans (memDef _ _)))
    subst T
    exact (h.cantor _).mpr ((graph822 _ _ _).mp g)
  exact fun tc => ⟨_,_,omega822 h.zf,bit822 h.zf,(graph822 _ _ _).mpr ((h.cantor _).mp tc)⟩

theorem DegreeSpace.fiber (h : DegreeSpace d) (ty : ap d.q t y) (x : M) :
    ap d.q x y ↔ mem x y := by
  constructor
  · exact fun e => (h.quotient _ _ e).mem_self
  intro xy
  have dx := (h.quotient _ _ ty).changeRepresentative xy
  obtain ⟨r,⟨_,xr⟩,_⟩ := h.quotientMap.2 x ((h.binary _).mp dx.1)
  exact (dx.unique (zf822 h.zf) (h.quotient _ _ xr)).symm ▸ xr

theorem DegreeSpace.deterministic (h : DegreeSpace d) (tc : E t d.C) (ni : d.N i)
    (bx : IU822Internal.binary x) (by' : IU822Internal.binary y)
    (tx : Machine.traced h.zf t i x) (ty : Machine.traced h.zf t i y) : x = y := by
  have z := zf822 h.zf
  have st := Machine.stableProgram h.zf ((h.binary _).mpr tc) ni tx
  apply SplitProof.binary_ext z bx by'
  intro j nj b
  obtain ⟨a,ja⟩ := Merge.read_exists bx nj
  obtain ⟨c,jc⟩ := Merge.read_exists by' nj
  obtain ⟨n,_,go⟩ := st.2 j a ja
  obtain rfl := go t tc (agrees_refl _ _) _ ty c jc
  exact ⟨fun e => (Oracle.binary_partialGraph z bx).2 _ _ _ ja e ▸ jc,
    fun e => (Oracle.binary_partialGraph z by').2 _ _ _ jc e ▸ ja⟩

theorem DegreeSpace.setting (h : DegreeSpace d) : Setting d := by
  have : Nonempty M := ⟨d.z⟩
  refine ⟨h.zf,h.ad,h.cantor,h.zero,h.zeroDigits,h.unitCode,h.quotientMap,?_⟩
  intro y yy
  obtain ⟨t,dy⟩ := h.degrees y yy
  have tc := (h.binary _).mp dy.1
  obtain ⟨a,⟨_,ta⟩,_⟩ := h.quotientMap.2 _ tc
  obtain rfl := dy.unique (zf822 h.zf) (h.quotient _ _ ta)
  refine ⟨⟨_,ta⟩,?_⟩
  obtain ⟨R,_,e⟩ := (zf842 h.zf).relSet y d.w (fun x i => Machine.traced h.zf t i x) (by tfm)
  have total (x : M) (xy : E x y) : ∃ j, d.N j ∧ ap R x j := by
    obtain ⟨j,nj,tr⟩ := Machine.programFor h.zf (((dy.2 _).mp ((memDef _ _).mpr xy)).1)
    exact ⟨j,nj,(e _ _).mpr ⟨xy,nj,tr⟩⟩
  obtain ⟨f,ff,ef⟩ := (zf842 h.zf).leastGraph y R total
  refine ⟨f,fn842.mp (ff.dom fun x => (h.fiber ta x).trans (memDef _ _)),?_⟩
  intro u v n un vn
  obtain ⟨uy,nn,tu⟩ := (e _ _).mp (ef _ _ un)
  obtain ⟨vy,_,tv⟩ := (e _ _).mp (ef _ _ vn)
  exact h.deterministic tc nn (dy.changeRepresentative ((memDef _ _).mpr uy)).1
    (dy.changeRepresentative ((memDef _ _).mpr vy)).1 tu tv

end IU846
