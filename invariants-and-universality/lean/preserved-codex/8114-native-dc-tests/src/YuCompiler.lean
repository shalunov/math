import YuCertificates

/-! Totality and exactness for the public least graph closure, including
all internally finite computations. No standard-omega induction over a model
program and no identification of an external enumeration are needed. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8114
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {Γ : Type u} {A : Ctx M Γ}
variable {i j k : Γ → N M} {x y : Γ → Real M} {f g : Γ → M.obj}
namespace Finite
variable {X : Real M} {r s t e i₀ y₀ : N M}

variable {p q l : Fn M} {a b : N M}

theorem search_rows (h : Implements X a p) (n i : N M) :
    ∃ t, Verified X t ∧ ∀ j, j < n → ∃ z, Row t a (cp i j) z := by
  apply D.ind (r:=fun k => ∃ t, Verified X t ∧
    ∀ j, j < k → ∃ z, Row t a (cp i j) z) _ _ _ n
  · apply D.exN
    let k := Num.norm (V.root M)
    let t := Num.norm (V.last (base M))
    apply D.and (verifiedD X t)
    apply D.allN
    let j := Num.norm (V.last (base M).up)
    apply D.imp (j.lt k.up.up)
    apply D.exN
    exact rowD t.up.up (Num.const _) ((Num.const _).cp j.up) (Num.norm (V.last _))
  · exact ⟨_,empty _,fun j e => (lt0 _ e).elim⟩
  rintro k ⟨t,v,g⟩
  obtain ⟨s,u,r⟩ := h.gives (cp i k)
  obtain ⟨z,d,o,w⟩ := merge v u
  refine ⟨z,d,fun j e => ?_⟩
  rcases ltS.mp e with rfl|m
  · exact ⟨_,w _ _ _ r⟩
  obtain ⟨_,q⟩ := g j m
  exact ⟨_,o _ _ _ q⟩

theorem search_code (h : Implements X a p)
    (d : ∀ i, p (cp i (q i)) = 0 ∧ ∀ j, j < q i → p (cp i j) ≠ 0) :
    Coded X q := by
  refine ⟨search a,fun i y => ⟨?_,?_⟩⟩
  · rintro ⟨t,v,r⟩
    obtain ⟨z,g⟩ := (rule_search _ _ _ _ _).mp (v _ _ _ r)
    apply anti ((total _ _).resolve_right (fun e => (d i).2 y e (h.read v z)))
    apply (total _ _).resolve_right
    intro u
    obtain ⟨_,p,l⟩ := g (q i) u
    exact l ((h.read v p).symm.trans (d i).1)
  rintro rfl
  obtain ⟨t,v,r⟩ := search_rows h (S (q i)) i
  apply insert v
  apply (rule_search _ _ _ _ _).mpr
  obtain ⟨y,g⟩ := r (q i) (next _)
  have z := (h.read v g).symm.trans (d i).1
  refine ⟨z ▸ g,fun j e => ?_⟩
  obtain ⟨u,f⟩ := r j (trans e (next _))
  exact ⟨u,f,fun w => (d i).2 j e ((h.read v f).trans w)⟩

def recValue (p q : Fn M) (i : N M) :=
  iter (p (lo i)) (fun j z => q (cp (lo i) (cp j z))) (hi i)

theorem rec_code (h : Implements X a p) (g : Implements X b q)
    (u : Inside (recValue p q)) (v : Inside q) :
    Coded X (recValue p q) := by
  let f := recValue p q
  have step (i : N M) : Step (M:=M) (fun j z => q (cp (lo i) (cp j z))) :=
    fun j z => (FnV.fixed v).call ((Num.const _).cp (j.cp z))
  have correct (n : N M) :
      ∀ i, hi i = n → ∀ y, Out X (prec a b) i y ↔ f i = y := by
    apply D.ind (r:=fun n => ∀ i, hi i = n → ∀ y, Out X (prec a b) i y ↔ f i = y) _ _ _ n
    · apply D.allN
      let i := Num.norm (V.last (base M))
      apply D.imp (i.hi.eq (Num.norm (V.root M)).up)
      apply D.allN
      let y := Num.norm (V.last (base M).up)
      exact (outD X (Num.const _) i.up y).iff (((FnV.fixed u).call i.up).eq y)
    · intro i e y
      have w : f i = p (lo i) := by unfold f recValue; rw [e,iter_zero _ (step i)]
      rw [w]
      constructor
      · rintro ⟨t,d,c⟩
        have m := (rule_prec _ _ _ _ _ _).mp (d _ _ _ c)
        rw [ite_eq_left e] at m
        exact h.read d m
      rintro rfl
      obtain ⟨t,d,c⟩ := h.gives (lo i)
      exact insert d ((rule_prec _ _ _ _ _ _).mpr (by rw [ite_eq_left e]; exact c))
    intro j ih i e y
    let z := cp (lo i) j
    have hz := ih z (hi_cp _ _)
    have w : f i = q (cp (lo i) (cp j (f z))) := by
      unfold f recValue z
      simp only [e,lo_cp,hi_cp]
      rw [iter_succ _ (step i)]
    have r (t y : N M) : Rule X t (prec a b) i y ↔
        ∃ m, Row t (prec a b) z m ∧ Row t b (cp (lo i) (cp j m)) y := by
      rw [rule_prec,e,ite_eq_right (sn _),pred_s]
    constructor
    · rintro ⟨t,d,c⟩
      obtain ⟨m,y₁,y₂⟩ := (r t y).mp (d _ _ _ c)
      rw [w,(hz m).mp ⟨t,d,y₁⟩]
      exact g.read d y₂
    rintro rfl
    rw [w]
    obtain ⟨t,d,c⟩ := (hz _).mpr rfl
    obtain ⟨s,k,l⟩ := g.gives (cp (lo i) (cp j (f z)))
    obtain ⟨_,a',b',c'⟩ := merge d k
    exact insert a' ((r _ _).mpr ⟨_,b' _ _ _ c,c' _ _ _ l⟩)
  exact ⟨prec a b,fun i => correct _ i rfl⟩

theorem compile (h : Computes (bit X) p) : ∃ e, Implements X e p := by
  obtain ⟨W,w⟩ := codedSet X
  have c : Closed (bit X) W := by
    intro t u m
    apply (w t).mpr
    refine ⟨u,?_⟩
    rcases m with rfl|rfl|⟨y,rfl⟩|⟨f,fW,r⟩|⟨f,g,fW,gW,r⟩|⟨f,g,l,fW,gW,lW,rfl⟩
    · exact baseCode (e:=ask M) (rule_ask X)
    · exact baseCode (e:=arg M) (rule_arg X)
    · exact baseCode (e:=const y) (fun t => rule_const X t y)
    · obtain ⟨a,d⟩ := ((w _).mp fW).2
      rcases r with rfl|rfl|rfl|r
      · exact unary d S (c:=incr a) (fun t => rule_incr X t a)
      · exact unary d lo (c:=projL a) (fun t => rule_projL X t a)
      · exact unary d hi (c:=projR a) (fun t => rule_projR X t a)
      exact search_code d r
    · obtain ⟨_,_,d⟩ := (w _).mp fW
      obtain ⟨v,_,e⟩ := (w _).mp gW
      rcases r with rfl|rfl|rfl
      · exact compose_code d e
      · exact pair_code d e
      exact rec_code d e u v
    obtain ⟨_,_,d⟩ := (w _).mp fW
    obtain ⟨_,_,e⟩ := (w _).mp gW
    obtain ⟨_,_,z⟩ := (w _).mp lW
    exact branch_code d e z
  exact ((w _).mp (h.2 W c)).2

end Finite
end IU8114
