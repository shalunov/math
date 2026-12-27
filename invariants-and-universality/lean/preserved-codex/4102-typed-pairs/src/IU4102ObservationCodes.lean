import IU4102FiniteReadBorel
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}
variable {D₀ D₁ T₀ T₁ m₀ m₁ n₀ n₁ r₀ r₁ b₀ b₁ U₂ U₃ : V}
variable {z₀ i₁ i₂ i₃ N : V}

structure RawObservations (w a X O I N z₀ i₁ i₂ i₃ : V) : Prop where
  plan : CoordinatePlan w a I N z₀ i₁ i₂ i₃
  basis : Basic w X O
  read : ∀ j U, val O j U ↔ j ∈ w ∧ IndexedRawCylinder X I N z₀ i₁ i₂ i₃ j U

theorem RawObservations.coordinate (obs : RawObservations w a X O I N z₀ i₁ i₂ i₃)
    (jw : j ∈ w) (co : CoordinateRead I N z₀ i₁ i₂ i₃ j i k n m) (dx : D ∈ X) :
    row O j D ↔ RawTest D i k n m := by
  obtain ⟨U,ju⟩ := total obs.basis.1 jw
  have raw : RawCylinder X i k n m U := by
    rcases ((obs.read j U).mp ju).2 with ⟨b,d,e,f,c,r⟩|⟨no,_⟩
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := obs.plan.unique j b d e f i k n m c co
      exact r
    · exact (no ⟨i,k,n,m,co⟩).elim
  refine ⟨?_,fun t => ⟨U,ju,(raw D).mpr ⟨dx,t⟩⟩⟩
  rintro ⟨U',ju',du'⟩
  exact ((raw D).mp ((unique obs.basis.1 ju' ju) ▸ du')).2

def PathIndex (I N z₀ i₁ i₂ i₃ i k p n j : V) : Prop :=
  ∃ m, val p n m ∧ CoordinateRead I N z₀ i₁ i₂ i₃ j i k n m

def pathIndexF (I N z₀ i₁ i₂ i₃ i k p n j : Nat) : F :=
  ex (both (valF (p+1) (n+1) 0)
    (coordinateReadF (I+1) (N+1) (z₀+1) (i₁+1) (i₂+1) (i₃+1) (j+1) (i+1) (k+1) (n+1) 0))

theorem pathIndexS (s : Nat → V) (I N z₀ i₁ i₂ i₃ i k p n j : Nat) :
    sat (pathIndexF I N z₀ i₁ i₂ i₃ i k p n j) s ↔
      PathIndex (s I) (s N) (s z₀) (s i₁) (s i₂) (s i₃) (s i) (s k) (s p) (s n) (s j) := by
  simp only [pathIndexF,PathIndex,exS,andS,valS,coordinateReadS,push]

def LeastPathIndex (w I N z₀ i₁ i₂ i₃ i k p n j : V) : Prop :=
  j ∈ w ∧ PathIndex I N z₀ i₁ i₂ i₃ i k p n j ∧
    ∀ l, l ∈ j → ¬ PathIndex I N z₀ i₁ i₂ i₃ i k p n l

def leastPathIndexF (w I N z₀ i₁ i₂ i₃ i k p n j : Nat) : F :=
  both (.mem j w) (both (pathIndexF I N z₀ i₁ i₂ i₃ i k p n j)
    (.all (.imp (.mem 0 (j+1)) (.imp
      (pathIndexF (I+1) (N+1) (z₀+1) (i₁+1) (i₂+1) (i₃+1) (i+1) (k+1) (p+1) (n+1) 0) .bot))))

theorem leastPathIndexS (s : Nat → V) (w I N z₀ i₁ i₂ i₃ i k p n j : Nat) :
    sat (leastPathIndexF w I N z₀ i₁ i₂ i₃ i k p n j) s ↔
      LeastPathIndex (s w) (s I) (s N) (s z₀) (s i₁) (s i₂) (s i₃) (s i) (s k) (s p) (s n) (s j) := by
  simp only [leastPathIndexF,LeastPathIndex,sat,andS,pathIndexS,Not,push]

theorem RawObservations.prefixCode (H : ZF V) (hw : omega w)
    (obs : RawObservations w a X O I N z₀ i₁ i₂ i₃)
    (ia : i ∈ a) (kw : k ∈ w) (gp : maps p w w) (dw : d ∈ w) :
    ∃ h, maps h d w ∧ ∀ n j, val h n j → PathIndex I N z₀ i₁ i₂ i₃ i k p n j := by
  obtain ⟨h,gh,read⟩ := codedGraph (A := el d) (T := el w) H ⟨d,fun _ => Iff.rfl⟩
    (LeastPathIndex w I N z₀ i₁ i₂ i₃ i k p)
    (leastPathIndexF 2 3 4 5 6 7 8 9 10 11 1 0)
    (push w (push I (push N (push z₀ (push i₁ (push i₂ (push i₃ (push i (push k (fun _ => p))))))))))
    (by intros; simp only [leastPathIndexS,push]) (by
      intro n nd
      have nw := (omegaOrd H hw).1 d dw n nd
      obtain ⟨m,nm⟩ := total gp nw
      obtain ⟨j,jw,c⟩ := obs.plan.onto i k n m ia kw nw (typed gp nm).2
      obtain ⟨Y,rY⟩ := sep H w (PathIndex I N z₀ i₁ i₂ i₃ i k p n)
        (pathIndexF 1 2 3 4 5 6 7 8 9 10 0)
        (push I (push N (push z₀ (push i₁ (push i₂ (push i₃ (push i (push k (push p (fun _ => n)))))))))) (by intro; simp only [pathIndexS,push])
      obtain ⟨b,by',small⟩ := H.2.1 Y (fun e => e j ((rY j).mpr ⟨jw,m,nm,c⟩))
      obtain ⟨bw,bp⟩ := (rY b).mp by'
      have good : LeastPathIndex w I N z₀ i₁ i₂ i₃ i k p n b := ⟨bw,bp,fun l lb pl =>
        small l lb ((rY l).mpr ⟨(omegaOrd H hw).1 b bw l lb,pl⟩)⟩
      refine ⟨b,bw,fun l => ⟨?_,fun eq => eq.symm ▸ good⟩⟩
      intro spec
      rcases comparable H (omegaOrd H hw) spec.1 bw with (lb|eq)|bl
      · exact (good.2.2 l lb spec.2.1).elim
      · exact eq
      · exact (spec.2.2 b bl bp).elim)
  exact ⟨h,gh,fun n j nj => ((read n j).mp nj).2.2.1⟩


end IU4102.Native
