import RR.ModelRoundDigits
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace RR.Internal.Rounding
universe u
variable {M : Model.{u}}
open Classical Computes Listing Consumer Chart OpenMass Radius
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

variable {f g h : Fn M} {i p j a w n : N M} {Z R : Real M} {q : Op M}

/-- The lower endpoint is certified by nonnegativity when it is zero. -/
def probes (i p a : N M) :=
  let t := only (compareAt (coordinate i) 0 (plus a (S 1)) p)
  if a = 0 then t else extra t (compareAt (coordinate i) 1 a p)

theorem probesPC (u : Computes (Null M) f) (v : Computes (Null M) g)
    (t : Computes (Null M) h) :
    Computes (Null M) (fun i => probes (f i) (g i) (h i)) := by
  have d := onlyPC (comparePC (coordinatePC u) (kon 0) (t.add (kon (S 1))) v)
  exact t.ifz d (extraPC d (comparePC (coordinatePC u) (kon 1) t v))

theorem probes_iff (Z : Real M) (i p a : N M) :
    Shows (probes i p a) Z ↔ FitsDigit Z i p a := by
  by_cases e : a = 0
  · simp only [probes,e,ite_true,only_spec,FitsDigit,true_or,true_and,BoundAt]
  simp only [probes,e,ite_false,extra_spec,only_spec,FitsDigit,false_or,BoundAt,and_comm]

def request (q : Op M) (w t i : N M) :=
  if i < lo w then probes i (lo w) (look w i) else q.need t

theorem requestPC (q : Op M) (u : Computes (Null M) f) (v : Computes (Null M) g)
    (t : Computes (Null M) h) :
    Computes (Null M) (fun i => request q (f i) (g i) (h i)) :=
  t.iflt u.left (probesPC t u.left (u.look t)) (q.asks.ap v)

/-- The precision of w is j+2, where the guide accepts the dyadic
2^(-j) at position n. Collect all probes and guide requests together. -/
def rounded (q : Op M) : Op M where
  live z :=
    let w := hi (lo z)
    let j := lo (hi z)
    let t := cp (cp (lo (lo z)) j) (lo (hi (hi z)))
    lo w = S (S j) ∧ q.live t ∧
      ∀ i, i < S (lo w) → Subword (request q w t i) (hi (hi (hi z)))
  need z := hi (hi (hi z))
  test := by
    have w := ident (o:=Null M) |>.left.right
    have j := ident (o:=Null M) |>.right.left
    have t := (ident.left.left.pair j).pair ident.right.right.left
    apply (Check.eq w.left j.succ.succ).both
    apply (q.test.pre t).both
    apply checkEvery _ w.left.succ
    exact subwordPC (requestPC q (w.ap ident.left) (t.ap ident.left) ident.right) ident.left.right.right.right
  asks := ident.right.right.right

theorem rounded_iff (q : Op M) (Z : Real M) (n w : N M) :
    Hits (rounded q) Z (cp n w) ↔
    ∃ j, lo w = S (S j) ∧ Hits q Z (cp n j) ∧ Fits Z w := by
  simp only [Hits,Fires,rounded,lo_cp,hi_cp]
  constructor
  · rintro ⟨z,⟨d,h,u⟩,b⟩
    have t := shown_sub (u (lo w) (next _)) b
    rw [request,ite_eq_right (nlt (refl _))] at t
    refine ⟨_,d,⟨_,h,t⟩,fun i l => ?_⟩
    have y := shown_sub (u i (ltS.mpr (.inr l))) b
    rwa [request,ite_eq_left l,probes_iff] at y
  rintro ⟨j,d,⟨a,h,b⟩,v⟩
  let t := cp (cp n j) a
  have g : Inside (request q w t) := (requestPC q (kon w) (kon t) ident).1
  obtain ⟨z,x,y⟩ := bundle g (X:=Z) (n:=S (lo w)) (by
    intro i _
    unfold request
    split
    · exact (probes_iff _ _ _ _).mpr (v i (by assumption))
    exact b)
  exact ⟨cp j (cp a z),by simp only [lo_cp,hi_cp]; exact ⟨⟨d,h,y⟩,x⟩⟩

theorem choose_rounded (h : Brackets f) (b : Cube f) (v : Below (record f) R)
    (t : ∀ n, ∃ j, Hits q (record f) (cp n j)) :
    ∃ (p : Op M) (L : Real M), Small L ∧ ∀ r, ¬AllOpen L r →
      Single (focus p) R r ∧ ∀ n, let w := indexAt (focus p) R r n
        ∃ j, lo w = S (S j) ∧ Hits q (record f) (cp n j) ∧ Fits (record f) w := by
  have u : ∀ n, ∃ w, Hits (rounded q) (record f) (cp n w) := by
    intro n
    obtain ⟨j,l⟩ := t n
    obtain ⟨w,d,z⟩ := fit_table h b (S (S j))
    exact ⟨w,(rounded_iff _ _ _ _).mpr ⟨j,d,l,z⟩⟩
  obtain ⟨p,L,d,g⟩ := choose_column (coordinates h) v u
  exact ⟨p,L,d,fun r m => ⟨(g _ m).1,fun n => (rounded_iff _ _ _ _).mp ((g _ m).2 n)⟩⟩

end RR.Internal.Rounding
