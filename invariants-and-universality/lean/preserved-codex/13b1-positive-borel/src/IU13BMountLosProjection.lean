import IU13BMountLosWitness
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}

namespace Los
variable {C' D' I' K' B' W₀ h' f' g' a' b' x' y' z' Z' Y₀ : M.obj}

variable (p₀ : Plane M Q κ Λ E F H T R P G)
include p₀

theorem projection (dec : Decoder M Q κ Λ E F l r) (nw : M.mem n M.omega)
    (hi : M.mem i n) (l₀ : TruthLift M Q κ Λ E P G n D B)
    (res : Resolves M Q κ n D i)
    (d : Large.project M n Q D i D') (b : Large.project M n P B i B') :
    TruthLift M Q κ Λ E P G n D' B' := by
  intro C m
  have c := array.mp m
  obtain ⟨C',c',v,rw'⟩ := res _ c
  obtain ⟨S,I,h,t,read⟩ := l₀ _ (array.mpr c')
  have atQ k (ik : M.mem k κ) x (mx : M.Map x n Q) (a : RowAt M C k x) :
      M.mem k S ↔ M.mem x D' := by
    obtain ⟨y,my,y'⟩ := point c' p₀.loc.trans (p₀.loc.rows _ nw _ c'.family) ik
    rw [h.2.2 _ ik _ my y',d]
    exact ⟨fun p => ⟨_,p,row_varies c c' v ik mx my a y'⟩,rw' _ ik _ _ mx my a y'⟩
  refine ⟨_,_,⟨h.1,h.2.1,atQ⟩,t,?_⟩
  intro a al s ms sa
  rw [b]
  constructor
  · intro ai
    obtain ⟨t',u,q⟩ := seed_varies p₀ c c' v hi al ms sa
    exact ⟨t',(read _ al _ u.2.1 q).mp ai,u⟩
  rintro ⟨y,yb,u⟩
  obtain ⟨k,J,K,kl,fj,ka,d₁,e,law⟩ := shift_witness p₀ dec c al sa hi u
  obtain ⟨T',A,m',z,r⟩ := l₀ K (array.mpr d₁)
  have ka' := (r _ kl _ u.2.1 e).mpr yb
  have w := triple_in kl al al
  have g := p₀.cube.sign w (p₀.cube.binary _ _ fj 0 1)
  have e₀ := p₀.cube.sign w (p₀.cube.unary _ _ z 0)
  have e₁ := p₀.cube.sign w (p₀.cube.unary _ _ t 1)
  obtain ⟨row',k',q,v₀,v₁⟩ := p₀.cube.realize
    (p₀.cube.meet w g (p₀.cube.meet w e₀ e₁)) w
  have eq := map_at dec.fst (q.mp ka)
  have j := (dec.fst.2 _ (k' 0)).1
  obtain ⟨x,mx,ax⟩ := point c p₀.loc.trans (p₀.loc.rows _ nw _ c.family) j
  obtain ⟨y',my,ay⟩ := point d₁ p₀.loc.trans (p₀.loc.rows _ nw _ d₁.family) (k' 0)
  have yd := (m'.2.2 _ (k' 0) _ my ay).mp (v₀.mp ka')
  have x' := (atQ _ j _ mx ax).mpr ((d _).mpr ⟨_,yd,law _ (k' 0) _ _ mx my ax ay⟩)
  exact v₁.mpr (eq ▸ x')
end Los
end IU13B1.Neeman
