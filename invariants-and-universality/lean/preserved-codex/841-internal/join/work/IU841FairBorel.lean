import IU841Binary
import IU822FairExistence

/-! Transport of the cylinder sigma algebra and exact fair cylinder
masses. No claim of a completed law is needed here. -/
open FirstOrder FirstOrder.Language
namespace IU841.Link
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {K : M}

open IU822Internal.DiagProb

theorem cyl822 (h : d.Inputs K) {s n x : M} (hx : E x d.C)
    (hs : fn (el n) (el d.b) s) (sx : sub s x) (a : M) :
    cylinder a x n ↔ d.cyl s a := by
  unfold cylinder Data.cyl spec
  simp only [memDef,binary822 h]
  exact forall_congr' fun y => iff_congr Iff.rfl
    (and_congr_right fun hy => (prefixAgrees h hx hs sx hy).symm)

theorem seq822 (h : d.ZF) (f D : M) :
    sequenceIn f D ↔ fn d.N (el D) f := by
  constructor
  · rintro ⟨w,hw,hf⟩
    obtain rfl := IU822Internal.zf_omega_unique (zf822 h) hw (omega822 h)
    exact (graph822 _ _ _).mp hf
  · exact fun hf => ⟨_,omega822 h,(graph822 _ _ _).mpr hf⟩

theorem union822 (h : d.ZF) {f F : M} (hf : fn d.N (el F) f) (a : M) :
    unionOf f a ↔ un f a := by
  unfold unionOf inUnion
  simp only [memDef,nat822 h,app822]
  exact forall_congr' fun x => iff_congr Iff.rfl
    (exists_congr fun i => exists_congr fun b =>
      ⟨And.right,fun t => ⟨(apTyped hf.1 t.1).1,t⟩⟩)

theorem subset822 (h : d.Inputs K) (a : M) : cantorSubset a ↔ sub a d.C := by
  unfold cantorSubset
  simp only [memDef,binary822 h]
  rfl

theorem sigma822 (h : d.Inputs K) (F : M) :
    cylinderSigma F ↔ d.sigma F := by
  unfold cylinderSigma
  simp only [memDef,subset822 h,binary822 h,nat822 h.zf,seq822 h.zf]
  constructor
  · rintro ⟨a,b,c,e⟩
    refine ⟨a,?_,c,?_⟩
    · rintro s ⟨n,hn,hs⟩
      obtain ⟨x,hx,sx⟩ := extendWord h hn hs
      obtain ⟨u,hu,cu⟩ := b x n hx hn
      exact ⟨u,hu,(cyl822 h hx hs sx u).mp cu⟩
    · intro f hf
      obtain ⟨u,hu,uu⟩ := e f hf
      exact ⟨u,hu,(union822 h.zf hf u).mp uu⟩
  · rintro ⟨a,b,c,e⟩
    refine ⟨a,?_,c,?_⟩
    · intro x n hx hn
      obtain ⟨s,hs,sx⟩ := wordPrefix h hx hn
      obtain ⟨u,hu,cu⟩ := b s ⟨n,hn,hs⟩
      exact ⟨u,hu,(cyl822 h hx hs sx u).mpr cu⟩
    · intro f hf
      obtain ⟨u,hu,uu⟩ := e f hf
      exact ⟨u,hu,(union822 h.zf hf u).mpr uu⟩

theorem bor822 (h : d.Inputs K) (a : M) : borel a ↔ d.bor a := by
  unfold borel Data.bor
  simp only [subset822 h,sigma822 h,memDef]

theorem unitStep (h : d.Inputs K) {i j x y : M} (hi : d.N i) (sj : sc i j)
    (ix : ap d.I i x) (jy : ap d.I j y) : d.na x x y := by
  obtain ⟨k,a,b,sk,ia,kb,dbl⟩ := h.unitCode.2.2 i hi
    (fun v hv => ((h.zf.empty v).mp hv).elim)
  obtain rfl := h.zf.unique sj sk
  obtain rfl := apUnique h.unitCode.1.1 ix ia
  obtain rfl := apUnique h.unitCode.1.1 jy kb
  exact dbl

theorem powerDigit (h : d.Inputs K) {n k : M} (hk : twoPower n k) : ap d.I n k := by
  unfold twoPower at hk
  simp only [nat822 h.zf,memDef,succ822,graph822,app822,add822 h.zf] at hk
  obtain ⟨hn,_,m,F,D,o,u,sm,ff,ho,su,fu,fk,t⟩ := hk
  obtain rfl := IU822Internal.zf_zero_unique (zf822 h.zf) ho (zero822 h.zf)
  obtain rfl := h.zf.unique su h.zf.one
  have all : ∀ i, d.N i → E i m → ∀ v, ap F i v → ap d.I i v := by
    apply h.zf.natInd (fun i => E i m → ∀ v, ap F i v → ap d.I i v)
    · change Form.P (fun v : Fin 1 → M => E (v 0) m →
          ∀ y, ap F (v 0) y → ap d.I (v 0) y)
      apply Form.imp (Form.mem (Form.varAt _) (Form.param _))
      apply Form.all
      exact Form.imp (Form.apDef (Form.param _) (Form.varAt _) (Form.varAt _))
        (Form.apDef (Form.param _) (Form.varAt _) (Form.varAt _))
    · intro _ v fv
      exact apUnique ff fu fv ▸ h.unitCode.2.1
    · intro i j hi sj ih jm v fv
      have ie : E i j := (sj _).mpr (.inr rfl)
      have ine : E i n := by
        rcases (sm j).mp jm with jn|rfl
        · exact h.zf.transitiveNat _ hn _ jn _ ie
        · exact ie
      obtain ⟨l,x,y,sl,fx,fy,a⟩ := t i ine
      obtain rfl := h.zf.unique sl sj
      obtain rfl := apUnique ff fy fv
      obtain ⟨u,⟨_,ju⟩,_⟩ := h.unitCode.1.1.2 _ (nextN h.zf hi sl)
      have ix := ih ((sm _).mpr (.inl ine)) x fx
      exact addUnique h.zf (unitStep h hi sl ix ju) a ▸ ju
  exact all n hn ((sm _).mpr (.inr rfl)) k fk

theorem fairBorel (h : d.Inputs K) :
    ∃ μ, IU822Internal.fairCoin μ ∧
      (∀ a, d.bor a ↔ ∃ v, ap μ a v) ∧
      ∀ n s, d.N n → fn (el n) (el d.b) s →
        ∃ a v k, d.cyl s a ∧ ap μ a v ∧ ap d.I n k ∧ rationalValue v d.o k := by
  let : Nonempty M := ⟨d.z⟩
  obtain ⟨μ,p⟩ := IU822Internal.zf_ad_fairCoin_exists (zf822 h.zf) (ad822 h.zf h.ad)
  refine ⟨μ,p,?_,?_⟩
  · obtain ⟨D,B,hD,hg,_⟩ := p.1
    intro a
    rw [← bor822 h,← hD.2,memDef]
    have f := (graph822 D B μ).mp hg
    exact ⟨fun ha => ((fn842.mpr f).2 a ha).exists,fun ⟨_,v⟩ => (apTyped f.1 v).1⟩
  · intro n s hn hs
    obtain ⟨x,hx,sx⟩ := extendWord h hn hs
    obtain ⟨a,v,o,b,k,c,av,ho,sb,pw,rv⟩ := p.2 x n ((binary822 h x).mpr hx)
      ((nat822 h.zf n).mpr hn)
    obtain rfl := IU822Internal.zf_zero_unique (zf822 h.zf) ho (zero822 h.zf)
    obtain rfl := h.zf.unique ((succ822 _ _).mp sb) h.zf.one
    exact ⟨a,v,k,(cyl822 h hx hs sx a).mp c,(app822 _ _ _).mp av,powerDigit h pw,rv⟩
end IU841.Link
