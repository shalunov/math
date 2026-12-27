import IU846BaireFamily
import IU822Merge

/-! Removing or restoring the first bit is computable in the literal
internal closure. The primitive recursion for restoration is proved
total by induction inside the model. -/
open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU822Internal IU822Internal.Oracle IU822Internal.Merge IU822Internal.JoinProof
namespace IU846.Laws
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M}
  {K x y r t i j k : M}

def tail (d : Data M) (x t : M) :=
  E t d.C ∧ ∀ i j, d.N i → sc i j → ∀ b, ap t i b ↔ ap x j b

theorem cutHead (h : d.Inputs K) (xc : E x d.C) :
    ∃ t, tail d x t ∧ turingLe t x := by
  have : Nonempty M := ⟨d.z⟩
  let R (i b : M) := ∃ j, sc i j ∧ ap x j b
  have fx := (h.cantor _).mp xc
  have un (i : M) (ni : d.N i) : ∃! b, R i b := by
    obtain ⟨j,nj,sj⟩ := (zf842 h.zf).next ni
    obtain ⟨a,⟨_,xa⟩,_⟩ := fx.2 _ nj
    refine ⟨a,⟨j,sj,xa⟩,?_⟩
    rintro b ⟨k,sk,xb⟩
    obtain rfl := h.zf.unique sk sj
    exact apUnique fx xb xa
  have ty : ∀ i b, d.N i → R i b → E b d.b := by
    rintro i b _ ⟨j,_,jb⟩
    exact (apTyped fx.1 jb).2
  obtain ⟨t,ft,et⟩ := (zf842 h.zf).assign d.w R (by fm) (el d.b) un ty
  have tc := (h.cantor _).mpr (fn842.mp ft)
  refine ⟨t,⟨tc,?_⟩,?_⟩
  · intro i j ni ij b
    refine ⟨?_,fun e => (et _ _).mpr ⟨ni,j,ij,e⟩⟩
    intro e
    obtain ⟨_,k,ik,kb⟩ := (et _ _).mp e
    exact h.zf.unique ik ij ▸ kb
  have z := zf822 h.zf
  have bx := (binary822 h _).mpr xc
  apply total_computed z bx ((binary822 h _).mpr tc)
    ((succ_computed z x).comp z (oracle_computed z bx))
  intro i b ib
  obtain ⟨ni,j,ij,jb⟩ := (et _ _).mp ((app822 _ _ _).mp ib)
  exact ⟨j,⟨(nat822 h.zf _).mpr ni,(succ822 _ _).mpr ij⟩,(app822 _ _ _).mpr jb⟩

theorem restoreHead (h : d.Inputs K) (xc : E x d.C) (tx : tail d x t) :
    turingLe x t := by
  have : Nonempty M := ⟨d.z⟩
  have z := zf822 h.zf
  have bx := (binary822 h _).mpr xc
  have bt := (binary822 h _).mpr tx.1
  have hz := zero822 h.zf
  have nz := hz.nat z
  obtain ⟨a,xa⟩ := read_exists bx nz
  have pa := binary_partialGraph z bx
  obtain ⟨f,hf,pf,ef⟩ := const_computed z t (pa.typed xa).2
  obtain ⟨g,hg,pg,eg⟩ := ((second_computed z t).comp z (first_computed z t)).comp z
    (oracle_computed z bt)
  let P (i : M) := ∀ b, app x i b → iterateAt f g d.z i b
  have all : ∀ i, d.N i → P i := by
    have dp : IU842.D₁ P := by tfm
    apply (zf842 h.zf).induct _ dp
    · intro b xb
      exact iterateAt.zero z g pf hz ((ef _ _).mpr ⟨nz,pa.2 _ _ _ xb xa⟩)
    intro i j ni ij ih b xb
    have inn := (nat822 h.zf _).mpr ni
    obtain ⟨v,xv⟩ := read_exists bx inn
    obtain ⟨k,ik⟩ := pairCode_total z inn (pa.typed xv).2
    obtain ⟨l,kl⟩ := pairCode_total z nz ik.2.2.1
    have tb := (app822 _ _ _).mpr ((tx.2 _ _ ni ij b).mpr ((app822 _ _ _).mp xb))
    exact (ih _ xv).step z pg ((succ822 _ _).mpr ij) ik kl
      ((eg _ _).mpr ⟨i,⟨k,⟨d.z,kl⟩,v,ik⟩,tb⟩)
  apply total_computed z bt bx (((const_computed z t nz).pair z
    (id_computed z t)).comp z (prec_computed z hf hg pf pg))
  intro i b ib
  have inn := (pa.typed ib).1
  obtain ⟨p,pr,run⟩ := all _ ((nat822 h.zf _).mp inn) _ ib
  exact ⟨p,⟨d.z,i,⟨inn,rfl⟩,⟨inn,rfl⟩,pr⟩,run⟩

end IU846.Laws
