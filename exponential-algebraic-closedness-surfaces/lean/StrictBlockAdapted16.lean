module
public import StrictMinimalDefective16
@[expose] public section
noncomputable section
open Set Matrix Cardinal AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n m r:ℕ} {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}

def inCoords (q:(Point n→ℂ)→ₐ[ℂ]K)(U:Rows n n):(Point n→ℂ)→ₐ[ℂ]K:=q.comp {
  toFun:=fun f=>f ∘ pairMap U
  map_one':=rfl,map_mul':=fun _ _=>rfl,map_zero':=rfl,map_add':=fun _ _=>rfl,commutes':=fun _=>rfl }

theorem adapted_generic (hq:Generic V q)(hc:ClosedG V)(U:Rows n n):Generic (pairMap U '' V) (inCoords q U):=by
  constructor
  · intro f h;exact hq.1 _ (fun p hp=>h _ ⟨p,hp,rfl⟩)
  · intro f hf hz p hp;obtain ⟨v,hv,rfl⟩:=hp
    exact q_project hc hq U hf hz v hv

theorem uncouple (U H:Rows n n)(eq:H*U=1)(p:Point n)(hp:Torus p.2):
    pairMap H (pairMap U p)=p:=by rw [←pair_comp H U hp,eq];exact Prod.ext (add_one _) (mon_one _)

theorem adapted_closed (hc:ClosedG V)(U H:Rows n n)(rt:U*H=1)(lt:H*U=1):ClosedG (pairMap U '' V):=by
  constructor
  · rintro _ ⟨p,hp,rfl⟩;exact mon_torus U (hc.1 p hp)
  · intro p tp cz
    refine ⟨pairMap H p,hc.2 _ (mon_torus H tp) ?_,uncouple H U rt p tp⟩
    intro f hf fe
    obtain ⟨g,h,hg,_,eq⟩:=clear_pair H hf
    apply (mul_eq_zero.mp ((eq p tp).2.trans (cz g hg ?_))).resolve_right (eq p tp).1
    rintro _ ⟨v,hv,rfl⟩
    rw [←(eq (pairMap U v) (mon_torus U (hc.1 v hv))).2,uncouple U H lt v (hc.1 v hv),fe v hv,zero_mul]

variable {k:ℕ}
def unSlots (H:Rows n n)(s:Fin k↪Fin n)(v:Coord n→ℂ):Fin n⊕Fin k→ℂ:=
  Sum.elim (fun i=>lin (H i) (fun j=>v (.inl j))) (fun j=>v (.inr (s j)))
theorem unSlots_poly (H:Rows n n)(s:Fin k↪Fin n)(E:MvPolynomial (Fin n ⊕ Fin k) ℂ):
    Poly (fun v=>MvPolynomial.eval (unSlots H s v) E):=(poly_eval E).comp _ (fun i=>by
      cases i with
      | inl j=>exact Poly.finsum Finset.univ _ (fun k=> (Poly.c (H j k:ℂ)).mul (Poly.x (Sum.inl k:Coord n)))
      | inr j=>exact Poly.x _)

theorem slot_back (U H:Rows n n)(lt:H*U=1)(s:Fin k↪Fin n)(p:Point n)(tp:Torus p.2)(i):
    unSlots H s (coords (pairMap U p)) i=EAC.joint (selectRows s*U) p i:=by
  cases i with
  | inl j=>exact congrFun (congrArg Prod.fst (uncouple U H lt p tp)) j
  | inr j=>exact (select_char s j (pairMap U p)).symm.trans ((congrFun (mon_comp (selectRows s) U tp) j).symm)

theorem unSlots_read (hq:Generic V q)(hc:ClosedG V)(U H:Rows n n)(lt:H*U=1)(s:Fin k↪Fin n)
    (E:MvPolynomial (Fin n ⊕ Fin k) ℂ):
    inCoords q U (fun p=>MvPolynomial.eval (unSlots H s (coords p)) E)=(totalField q).val (MvPolynomial.aeval (slowTuple q (selectRows s*U)) E):=by
  change q (fun p=>MvPolynomial.eval (unSlots H s (coords (pairMap U p))) E)=_
  rw [q_eval,←AlgHom.comp_apply,MvPolynomial.comp_aeval]
  apply congrArg (fun z=>MvPolynomial.aeval z E)
  funext i;change q (fun p=>unSlots H s (coords (pairMap U p)) i)=(slowTuple q (selectRows s*U) i:K)
  rw [slowTuple_val hq hc];exact q_zero hq (fun p hp=>slot_back U H lt s p (hc.1 p hp) i)
end EAC.ResultI.Weighted15.Block16
end
