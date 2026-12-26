import IU844Combine
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {A : Arithmetic M}
variable {i j k n l r u v h B d N K D S : Num A}
variable {b R Y U a p s X E T W Z V Q J F g μ y t : M}
set_option maxHeartbeats 26000000
set_option maxRecDepth 7800


theorem Matching.children (tb : Two b) (mp : Maps p K.val Y) (fy : FuncSpace l.val b Y)
    (js : Sub J K.val) (nl : n < l) (ms : Maps s n.val b)
    (ma : Matching p n.val s J) (sj : Size J j) :
    ∃ J₀ J₁ s₀ s₁, ∃ i h : Num A, j = i+h ∧ Disj J₀ J₁ ∧ Union J₀ J₁ J ∧
      Sub J₀ K.val ∧ Sub J₁ K.val ∧ Size J₀ i ∧ Size J₁ h ∧
      Maps s₀ (n+1).val b ∧ Maps s₁ (n+1).val b ∧ PrefixEq s₀ s n.val ∧ PrefixEq s₁ s n.val ∧
      Matching p (n+1).val s₀ J₀ ∧ Matching p (n+1).val s₁ J₁ := by
  obtain ⟨z,o,ez,so,sb⟩ := tb
  obtain ⟨J₀,h₀⟩ := A.zf.sep (fun i => ∃ y, App p i y ∧ App y n.val z) J (by inside)
  have sub : Sub J₀ J := fun x h => ((h₀ x).1 h).1
  obtain ⟨J₁,h₁⟩ := A.zf.diff J J₀
  have sub' : Sub J₁ J := fun x h => ((h₁ x).1 h).1
  obtain ⟨i,si⟩ := sj.subset sub
  obtain ⟨h,sh,e⟩ := sj.diff si sub h₁
  obtain ⟨disj,un⟩ := h₁.partition sub
  have m₀ : Matching p n.val s J₀ := fun i y h => ma i y (sub i h)
  have m₁ : Matching p n.val s J₁ := fun i y h => ma i y (sub' i h)
  have ok : ∀ i y, i ∈ᵐ J₀ → App p i y → App y n.val z := by
    intro x y xj py
    obtain ⟨_,v,pv,vz⟩ := (h₀ x).1 xj
    exact mp.1.unique pv py ▸ vz
  have ok' : ∀ i y, i ∈ᵐ J₁ → App p i y → App y n.val o := by
    intro x y xj py
    obtain ⟨xJ,no⟩ := (h₁ x).1 xj
    have my := (fy y).1 (mp.2 x y (js x xJ) py)
    obtain ⟨a,ya⟩ := my.1.total nl
    rcases (sb a).1 (my.2 _ a nl ya) with ao|rfl
    · rcases (so a).1 ao with az|rfl
      · exact absurd az (ez _)
      · exact False.elim (no ((h₀ x).2 ⟨xJ,y,py,ya⟩))
    · exact ya
  obtain ⟨s₀,ms₀,pr₀,w₀⟩ := Matching.push (K := K) (l := l) (n := n)
    mp fy (sub.trans js) ms m₀ ((sb z).2 (.inl so.mem)) ok (Num.succ n)
  obtain ⟨s₁,ms₁,pr₁,w₁⟩ := Matching.push (K := K) (l := l) (n := n)
    mp fy (sub'.trans js) ms m₁ sb.mem ok' (Num.succ n)
  exact ⟨J₀,J₁,s₀,s₁,i,h,e,disj,un,sub.trans js,sub'.trans js,si,sh,ms₀,ms₁,pr₀,pr₁,w₀,w₁⟩

end IU844
