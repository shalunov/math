module
public import WeightedNestedInflate16
@[expose] public section
noncomputable section
open Set Matrix Cardinal AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n k m r:ℕ} {V W:Set (Point n)} {R:Point n→Prop} {X:Set (Vec n)}
    {q:(Point n→ℂ)→ₐ[ℂ]K}
theorem slow_kernel_extend (hq:Generic V q)(sf:Surface V)(A:Rows k n)
    (lo:AtLeast V (EAC.joint A) (k+1))(hi:¬AtLeast V (EAC.joint A) (k+2))
    (b:Fin r↪Fin k)(F:LaurentRing (slowField q (noneRows n)) r)(ir:Irreducible F)
    (small:relativeEval hq sf.1.1 (noneRows n) (selectRows b*A) F=0):
    Prime (inflate b F) ∧∀G,relativeEval hq sf.1.1 (noneRows n) A G=0 ↔ inflate b F∣G:=by
  obtain ⟨H,ph,all⟩:=slow_equation hq sf A lo hi
  have z:relativeEval hq sf.1.1 (noneRows n) A (inflate b F)=0:=(rel_coset hq sf.1.1 _ _ _ F).trans small
  have as:=ph.irreducible.associated_of_dvd (inflate_irreducible b F ir) ((all _).mp z)
  exact ⟨as.prime_iff.mp ph,fun G=>(all G).trans (as.dvd_iff_dvd_left)⟩

theorem keep_slow_display (hq:Generic V q)(hc:ClosedG V)(U H:Rows n n)(rt:U*H=1)(lt:H*U=1)
    (A0:Rows 0 n)(ha:selectRows (emptySlot n)*U=A0)(e:Fin r↪Fin n)(s:Set (Fin n))(incl:range e⊆s)
    (F:LaurentRing (slowField q A0) r)(zero:relativeEval hq hc A0 (selectRows e*U) F=0):
    ∃Fs:LaurentRing (slowField q (selectRows (emptySlot n)*U)) r,
      HEq Fs F ∧ Nonempty (DisplayUnder V q U (emptySlot n) (selectRows e) s Fs):=by
  subst A0
  exact ⟨F,HEq.rfl,actual_display hc hq U H rt lt _ _ _ (extend_inj e) (fun v j hj=>extend_supported e v j (mt (@incl j) hj)) F zero⟩

set_option maxHeartbeats 800000 in
/-- Both defining prime ideals in *all* their variables. The slow Newton
polynomial is extended unchanged from the minimal defective rows. The stored
slow and fast displays keep exact nonzero coefficients up to one common
factor and an explicit term bijection, not just vanishing on the variety. -/
theorem original_tower (hq:Generic V q)(sf:Surface V)(st:Strict V)(M:FiberModel V R W)
    (U H:Rows n n)(rt:U*H=1)(lt:H*U=1)(η:(Fin k⊕Fin m)≃Fin n)
    (kp:0<k)(kn:k<n)(b:Fin r↪Fin k)
    (fd:DefRows W X (selectRows (b.trans (leftPick η))*U))
    (minim:∀i,i<r→∀C:Rows i n,¬DefRows W X C):
    let s:=leftPick η;let g:=rightPick η;let A:=selectRows s*U;let e:=b.trans s;let C:=selectRows g*U
    AtLeast V (EAC.joint A) (k+1) ∧ ¬AtLeast V (EAC.joint A) (k+2) ∧
    ∃F:LaurentRing (slowField q (noneRows n)) r,Prime F ∧ FullQ (supportDirections F) ∧
    Prime (inflate b F) ∧ (∀G,relativeEval hq sf.1.1 (noneRows n) A G=0 ↔ inflate b F∣G) ∧
    (∃Fs:LaurentRing (slowField q (selectRows (emptySlot n)*U)) r,
      HEq Fs F ∧ Nonempty (DisplayUnder V q U (emptySlot n) (selectRows e) (range s) Fs)) ∧
    ∃Q:LaurentRing (slowField q A) m,Prime Q ∧ FullQ (supportDirections Q) ∧
    (∀G,relativeEval hq sf.1.1 A C G=0 ↔ Q∣G) ∧
    Nonempty (DisplayUnder V q U s (selectRows g) (range s)ᶜ Q):=by
  intro s g A e C
  let B:=selectRows e*U
  have db:selectRows b*A=B:=by change _*(_*_)=_*_;rw [←Matrix.mul_assoc,select_comp]
  obtain ⟨F,pf,ker,sp⟩:=original_minimal_equation hq sf M B fd minim
  have fz:relativeEval hq sf.1.1 (noneRows n) B F=0:=(ker F).mpr (dvd_refl F)
  have small:relativeEval hq sf.1.1 (noneRows n) (selectRows b*A) F=0:=db ▸ fz
  obtain ⟨lo,hi⟩:=enlarged_rank hq sf M A (row_inherit s U H rt) kp kn (selectRows b) (extend_inj b) F pf.ne_zero small
  obtain ⟨pc,ec⟩:=slow_kernel_extend hq sf A lo hi b F pf.irreducible small
  refine ⟨lo,hi,F,pf,sp,pc,ec,?_,?_⟩
  · have incl:range e⊆range s:=by rintro _ ⟨j,rfl⟩;exact ⟨b j,rfl⟩
    exact keep_slow_display hq sf.1.1 U H rt lt (noneRows n) (Subsingleton.elim _ _) e (range s) incl F fz
  · let E:=H*(selectRows s)ᵀ;let G:=H*(selectRows g)ᵀ
    obtain ⟨Q,pq,eq⟩:=generic_relative_equation hq sf.1.1 sf.2.1 A E C G (in_split U H lt η) (split_counts η) lo hi
    have z:= (eq Q).mpr (dvd_refl Q)
    refine ⟨Q,pq,strict_fast_span hq sf A st E C G (split_counts η) (in_split U H lt η) lo hi Q pq.irreducible z,eq,?_⟩
    apply actual_display sf.1.1 hq U H rt lt s (selectRows g) (range s)ᶜ (extend_inj g) _ Q z
    intro v;exact right_comp η ▸ extend_supported g v
end EAC.ResultI.Weighted15.Block16
end
