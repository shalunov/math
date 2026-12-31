import MartinLR.Recovery.Pullback
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Computes
noncomputable section
namespace MartinLR.Recovery
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4600
variable {Γ : Type u} {A : Ctx M Γ}
variable {x y z r s t b m c U W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {a d f : Fn M}

variable {G : Real M → Prop} {R : Real M → Real M → Prop}

/-- x is fixed. The closed graph stores the entire outer tape as the
second coordinate, including the scheduling tape. -/
def Allow (x : Real M) (G : Real M → Prop) (z s : Real M) :=
  G (join z s) ∧ Outside x s

def UnionAt (x : Real M) (G : Real M → Prop) (z : Real M) :=
  ∃ s, Allow x G z s

theorem union_closed (p : EffectivelyClosed x G) : EffectivelyClosed x (UnionAt x G) := by
  have a := project_join (ec_inter p ((Reader.self x).odd.pull (outside_closed x)))
  simp only [id,odd_join] at a
  exact a

theorem allow_closed (p : EffectivelyClosed x G) (z : Real M) :
    EffectivelyClosed (join x z) (Allow x G z) :=
  ec_inter (((Reader.fixed (join_r x z)).weave (Reader.self _)).pull (ec_mono p (join_l _ _)))
    (ec_mono (outside_closed x) (join_l _ _))

def SectionAt (G : Real M → Prop) (s z : Real M) := G (join z s)

theorem outer_section (h : Least R (UnionAt x G) z) (a : Allow x G z s) :
    Least R (SectionAt G s) z :=
  ⟨a.1,fun _ v => h.2 _ ⟨s,v,a.2⟩⟩

theorem outer_attainment (d : EffectivelyClosed x G) (l : Least R (UnionAt x G) z)
    (h : ∀ s, Outside x s → Least R (SectionAt G s) z → MartinLof (join x s) z) :
    MarkAt R x z ∧ Positive (Allow x G z) := by
  obtain ⟨s,a⟩ := l.1
  have w := h s a.2 (outer_section l a)
  exact ⟨⟨random_down (join_l _ _) w,_,union_closed d,l⟩,
    random_positive (allow_closed d z) a (swap_random a.2.random w)⟩

theorem outer_pullback {H P : Real M → Real M → Prop} {k : N M}
    (d : EffectivelyClosed x G) (o : AddressOrder M)
    (e : ∀ s, Outside x s → SectionAt G s = Back (H s) (P s))
    (u : ∀ s, Outside x s → EffectivelyClosed (join x s) (H s) ∧
      VolumeBound (H s) k ∧ Reflects (Blocks LexLE o.Lex) (join x s) (H s))
    (v : ∀ s, Outside x s →
      ∃ m, MartinLof (join x s) m ∧ Least (Blocks LexLE o.Lex) (P s) m) :
    ∃ z, MarkAt (Blocks LexLE o.Lex) x z ∧ Positive (Allow x G z) ∧
      ∀ s, Allow x G z s → ∃ m, MartinLof (join x s) m ∧
        Least (Blocks LexLE o.Lex) (P s) m ∧ H s (join m z) := by
  let R := Blocks LexLE o.Lex
  have a (s) (w : Outside x s) :
      ∃ z, Least R (SectionAt G s) z ∧ MartinLof (join x s) z ∧
        ∃ m, MartinLof (join x s) m ∧ Least R (P s) m ∧ H s (join m z) := by
    obtain ⟨h,j,r⟩ := u s w
    obtain ⟨m,t,l⟩ := v s w
    obtain ⟨z,y,f,g⟩ := pull_minimum h j r t l
    rw [e s w]
    exact ⟨z,g,f,m,t,l,y⟩
  obtain ⟨s,w⟩ := outside_ne x
  obtain ⟨m,g,_⟩ := a s w
  obtain ⟨z,l⟩ := blocks_minimum o (union_closed d) ⟨m,s,g.1,w⟩
  have t (s) (q : Outside x s) (j : Least R (SectionAt G s) z) :
      MartinLof (join x s) z ∧ ∃ m, MartinLof (join x s) m ∧
        Least R (P s) m ∧ H s (join m z) := by
    obtain ⟨y,k,p⟩ := a s q
    have eq := blocks_anti lex_anti o.antisymm _ _ (k.2 _ j.1) (j.2 _ k.1)
    rwa [←eq]
  obtain ⟨p,b⟩ := outer_attainment d l (fun s q j => (t s q j).1)
  exact ⟨z,p,b,fun s q => (t s q.2 (outer_section l q)).2⟩

/-- Positive attainment survives every almost sure outer restriction.
The selected observation program and cylinder are both internal. -/
theorem outer_program (ad : AD M) {F : Real M → M.obj} {T : N M → Real M → Prop}
    (a : Positive (Allow x G z)) (d : ChoiceDef M T) (e : AdjoinsAE F x)
    (u : F x = degree y) (v : AE (fun s => Allow x G z s →
      F (join x s) = degree (join y s) → ∃ i, T i s)) :
    ∃ i p, NearFull (T i) p :=
  positive_program ad d a ((e.both v).mono fun _ h g => h.2 g (h.1 y u))

end MartinLR.Recovery
