import IU844Power
namespace IU844
universe u
variable {M : Type u} [L.Structure M]
variable {A : Arithmetic M} {i j k : Num A} {U V W X Y Z P Q x b : M}
set_option maxHeartbeats 28000000
set_option maxRecDepth 7600

theorem Num.pow_eq (i j : Num A) (p : NExpTwo i.val j.val) : pow2 i = j := by
  obtain ⟨P,hp,e⟩ := p
  exact ((Size.self i).power hp).unique e

theorem pow2_add (i j : Num A) : pow2 (i+j) = pow2 i * pow2 j := by
  let R := fun n => ∃ a b c, NAdd i.val n a ∧ NExpTwo n b ∧ NExpTwo a c ∧
    NMul (pow2 i).val b c ∧ a ∈ᵐ A.w ∧ b ∈ᵐ A.w ∧ c ∈ᵐ A.w
  refine Num.induction (fun j => pow2 (i+j) = pow2 i * pow2 j) R ?_ ?_ ?_ ?_ j
  · unfold R
    repeat' first | apply FO.add | apply FO.expTwo | apply FO.mul | in_step
  · intro k
    constructor
    · intro e
      have h := Num.mul (pow2 i) (pow2 k)
      rw [← e] at h
      exact ⟨_,_,_,Num.add i k,pow2_exp k,pow2_exp (i+k),h,(i+k).mem,(pow2 k).mem,(pow2 (i+k)).mem⟩
    · rintro ⟨a,b,c,ia,kb,ac,bc,aw,bw,cw⟩
      rw [Num.add_eq i k ⟨a,aw⟩ ia,Num.pow_eq k ⟨b,bw⟩ kb,Num.pow_eq ⟨a,aw⟩ ⟨c,cw⟩ ac]
      exact (Num.mul_eq _ _ _ bc).symm
  · rw [add_zero,pow2_zero,mul_one]
  · intro n h
    rw [← add_assoc,pow2_next,pow2_next,h,mul_add]

theorem pow2_large (i : Num A) : i < pow2 i := by
  let R := fun n => ∃ a, NExpTwo n a ∧ a ∈ᵐ A.w ∧ n ∈ᵐ a
  refine Num.induction (fun n => n < pow2 n) R ?_ ?_ ?_ ?_ i
  · unfold R
    repeat' first | apply FO.expTwo | in_step
  · intro k
    refine ⟨fun h => ⟨_,pow2_exp k,(pow2 k).mem,h⟩,?_⟩
    rintro ⟨a,pa,aw,ka⟩
    rw [Num.pow_eq k ⟨a,aw⟩ pa]
    exact ka
  · rw [pow2_zero]
    exact zero_lt_one
  · intro n ih
    rw [pow2_next]
    exact lt_of_le_of_lt (Num.succ_le.mpr ih)
      (lt_add_of_pos_right _ (lt_of_le_of_lt (Num.nonneg n) ih))

theorem pow2_pos (i : Num A) : 0 < pow2 i :=
  lt_of_le_of_lt (Num.nonneg i) (pow2_large i)

theorem pow2_mono (h : i ≤ j) : pow2 i ≤ pow2 j := by
  obtain ⟨v,rfl⟩ := Num.exists_plus h
  rw [pow2_add]
  exact le_mul_of_one_le_right (Num.nonneg _) (by simpa using Num.succ_le.mpr (pow2_pos v))

theorem Num.lowerPower (i : Num A) (h : 0 < i) :
    ∃ j : Num A, pow2 j ≤ i ∧ i < pow2 j + pow2 j := by
  obtain ⟨X,hX⟩ := A.zf.sep (fun n => ∃ a, NExpTwo n a ∧ a ∈ᵐ A.w ∧ i.val ∈ᵐ a) A.w
    (by repeat' first | apply FO.expTwo | in_step)
  have test : ∀ n : Num A, n.val ∈ᵐ X ↔ i < pow2 n := by
    intro n
    rw [hX n.val]
    refine ⟨?_,fun p => ⟨n.mem,_,pow2_exp n,(pow2 n).mem,p⟩⟩
    rintro ⟨_,v,pv,vw,iv⟩
    rw [Num.pow_eq _ ⟨v,vw⟩ pv]
    exact iv
  obtain ⟨v,vx,mi⟩ := A.zf.minimum A.hw (s := X) (fun n p => ((hX n).1 p).1)
    ⟨_,(test i).2 (pow2_large i)⟩
  let n : Num A := ⟨v,((hX v).1 vx).1⟩
  have in' := (test n).1 vx
  rcases A.zf.naturalCases A.hw n.mem with e|⟨u,uw,s⟩
  · obtain eq : n = 0 := ext (A.zf.emptyUnique e A.ez)
    rw [eq,pow2_zero] at in'
    exact absurd in' (not_lt_of_ge (by simpa using succ_le.mpr h))
  · let j : Num A := ⟨u,uw⟩
    have nj : n = j+1 := ext (A.zf.succUnique s (succ j))
    rw [nj,pow2_next] at in'
    exact ⟨j,le_of_not_gt (fun e => A.zf.not_mem_self u (mi _ ((test j).2 e) _ s.mem)),in'⟩

theorem Size.words (i : Num A) (tb : Two b) (fs : FuncSpace i.val b W) : Size W (pow2 i) := by
  obtain ⟨z,o,ez,so,sb⟩ := tb
  obtain ⟨P,hp,e⟩ := pow2_exp i
  have tot : ∀ X, X ∈ᵐ P → ∃! s, Marked i.val b z o X s :=
    fun X _ => A.zf.marked i.val X so sb
  obtain ⟨g,gg,rg⟩ := A.zf.graphOf _ P (FO.marked i.val b z o) tot
  refine Size.move (X := P) e ⟨g,⟨⟨gg,fun _ s _ gs => (fs s).2 ((rg _ _).1 gs).2.1⟩,?_⟩,?_⟩
  · intro s sw
    obtain ⟨X,sub,m⟩ := ((fs s).1 sw).bits A.zf ez so sb
    have xp := (hp X).2 sub
    exact ⟨X,xp,(rg X s).2 ⟨xp,m⟩⟩
  · intro X Y s xs ys
    obtain ⟨xp,m⟩ := (rg X s).1 xs
    obtain ⟨yp,m'⟩ := (rg Y s).1 ys
    refine A.zf.ext X Y ?_
    intro j
    by_cases h : j ∈ᵐ i.val
    · exact (m.2 j h).1.trans (m'.2 j h).1.symm
    · exact iff_of_false (fun t => h ((hp X).1 xp j t)) (fun t => h ((hp Y).1 yp j t))
end IU844
