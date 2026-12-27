import IU4102FibreUnique
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace IU4102.Native
open IU4103 IU4103.Form IU4101
universe u
variable {V : Type u} [Membership V V]


variable {w a L W P A G K M C E Q X B F' R Y O U U' T J J' D D' S S' I H₀ V₀ V₁
  i j k l m n x y z r b d f g h t u v p q c e τ σ s' : V}
variable {π o ρ ρ' c' i' k' l' m' n' θ F₀ Z Z' U₀ U₁ H₁ c₀ c₁ e₀ e₁ p₀ p₁ q₀ q₁ : V}

def rosterNumberF (I z o k i j : Nat) : F :=
  ex (both (valF (I+1) 0 (k+1)) (both (valF 0 (z+1) (i+1)) (valF 0 (o+1) (j+1))))

theorem rosterNumberS (s : Nat → V) (I z o k i j : Nat) :
    sat (rosterNumberF I z o k i j) s ↔ PairNumber (s I) (s z) (s o) (s k) (s i) (s j) := by
  simp only [rosterNumberF,PairNumber,exS,andS,valS,push]

def FirstNumber (w I z o i j k : V) : Prop :=
  k ∈ w ∧ PairNumber I z o k i j ∧ ∀ l, l ∈ k → ¬ PairNumber I z o l i j

def firstNumberF (w I z o i j k : Nat) : F :=
  both (.mem k w) (both (rosterNumberF I z o k i j)
    (.all (.imp (.mem 0 (k+1)) (.imp (rosterNumberF (I+1) (z+1) (o+1) 0 (i+1) (j+1)) .bot))))

theorem firstNumberS (s : Nat → V) (w I z o i j k : Nat) :
    sat (firstNumberF w I z o i j k) s ↔
      FirstNumber (s w) (s I) (s z) (s o) (s i) (s j) (s k) := by
  simp only [firstNumberF,FirstNumber,andS,sat,rosterNumberS,Not,push]

theorem firstNumber (H : ZF V) (hw : omega w) (num : PairNumbering w I z o)
    (iw : i ∈ w) (jw : j ∈ w) :
    ∃ k, k ∈ w ∧ ∀ l, FirstNumber w I z o i j l ↔ l = k := by
  obtain ⟨T,read⟩ := sep H w (fun k => PairNumber I z o k i j)
    (rosterNumberF 1 2 3 0 4 5) (push I (push z (push o (push i fun _ => j))))
    (by intro; simp only [rosterNumberS,push])
  obtain ⟨x,xw,nx⟩ := num.encode i j iw jw
  obtain ⟨k,kt,mk⟩ := H.2.1 T (fun e => e x ((read x).mpr ⟨xw,nx⟩))
  obtain ⟨kw,nk⟩ := (read k).mp kt
  have good : FirstNumber w I z o i j k :=
    ⟨kw,nk,fun l lk nl => mk l lk ((read l).mpr ⟨(omegaOrd H hw).1 k kw l lk,nl⟩)⟩
  refine ⟨k,kw,fun l => ⟨?_,fun e => e.symm ▸ good⟩⟩
  intro test
  rcases comparable H (omegaOrd H hw) test.1 kw with (lk|eq)|kl
  · exact (good.2.2 l lk test.2.1).elim
  · exact eq
  · exact (test.2.2 k kl nk).elim

structure RichDigits (w π σ : V) : Prop where
  project : maps π w w
  mark : maps σ w w
  inject : inj σ
  sectionAt : ∀ i k, val σ i k → val π k i
  many : ∀ i, i ∈ w → emb (el w) (fun k => val π k i)
  spare : emb (el w) (fun k => k ∈ w ∧ ¬ ∃ i, val σ i k)

theorem richDigits (H : ZF V) (hw : omega w) (ad : AD w) :
    ∃ π σ, RichDigits w π σ := by
  obtain ⟨I,z,o,num⟩ := pairNumberingExists H hw ad
  obtain ⟨e,ew,ze⟩ := hw.1.1
  obtain ⟨b,bw,eb⟩ := hw.1.2 e ew
  obtain ⟨π,gπ,read⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (fun k i => ∃ j, PairNumber I z o k i j)
    (ex (rosterNumberF 3 4 5 2 1 0)) (push I (push z fun _ => o))
    (by intros; simp only [exS,rosterNumberS,push]) (by
      intro k kw
      obtain ⟨i,j,iw,_,n⟩ := num.decode k kw
      exact ⟨i,iw,fun l => ⟨fun ⟨t,nt⟩ => (num.unique k l t i j nt n).1,fun eq => ⟨j,eq.symm ▸ n⟩⟩⟩)
  obtain ⟨σ,gσ,read'⟩ := codedGraph (A := el w) (T := el w) H ⟨w,fun _ => Iff.rfl⟩
    (fun i k => FirstNumber w I z o i e k) (firstNumberF 2 3 4 5 1 6 0)
    (push w (push I (push z (push o fun _ => e)))) (by intros; simp only [firstNumberS,push])
    (fun _ iw => firstNumber H hw num iw ew)
  have inv (i k : V) (ik : val σ i k) : val π k i := by
    have spec := ((read' i k).mp ik).2
    exact (read k i).mpr ⟨spec.1,e,spec.2.1⟩
  refine ⟨π,σ,gπ,gσ,fun i j k ik jk => unique gπ (inv i k ik) (inv j k jk),inv,?_,?_⟩
  · intro i iw
    obtain ⟨f,gf,rf⟩ := codedGraph (A := el w) (T := fun k => val π k i) H ⟨w,fun _ => Iff.rfl⟩
      (FirstNumber w I z o i) (firstNumberF 2 3 4 5 6 1 0)
      (push w (push I (push z (push o fun _ => i)))) (by intros; simp only [firstNumberS,push])
      (fun j jw => by
        obtain ⟨k,kw,m⟩ := firstNumber H hw num iw jw
        exact ⟨k,(read k i).mpr ⟨kw,j,((m k).mpr rfl).2.1⟩,m⟩)
    exact ⟨f,gf,fun j l k jk lk =>
      (num.unique k i j i l ((rf j k).mp jk).2.2.1 ((rf l k).mp lk).2.2.1).2⟩
  · obtain ⟨f,gf,rf⟩ := codedGraph (A := el w) (T := fun k => k ∈ w ∧ ¬ ∃ i, val σ i k)
      H ⟨w,fun _ => Iff.rfl⟩ (fun i k => FirstNumber w I z o i b k) (firstNumberF 2 3 4 5 1 6 0)
      (push w (push I (push z (push o fun _ => b)))) (by intros; simp only [firstNumberS,push])
      (fun i iw => by
        obtain ⟨k,kw,m⟩ := firstNumber H hw num iw bw
        refine ⟨k,⟨kw,?_⟩,m⟩
        rintro ⟨j,jk⟩
        have eq := (num.unique k i b j e ((m k).mpr rfl).2.1 ((read' j k).mp jk).2.2.1).2
        have lt : e ∈ b := succMem eb
        rw [eq] at lt
        exact ze e lt)
    exact ⟨f,gf,fun i j k ik jk =>
      (num.unique k i b j b ((rf i k).mp ik).2.2.1 ((rf j k).mp jk).2.2.1).1⟩


end IU4102.Native
