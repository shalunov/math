import IU844Terminal
namespace IU844
universe u
variable {M : Type u} [L.Structure M] {A : Arithmetic M}
variable {i j k n l r u v h B d N K D S : Num A}
variable {b R Y U a p s X E T W Z V Q J F g μ y t : M}
set_option maxHeartbeats 26000000
set_option maxRecDepth 7800


def Stage (w r D R p μ l Y b K W n : M) : Prop :=
  ∀ s J T k, Maps s n b → Sub J K → Matching p n s J → Sub T W →
    Radius w n k → Solid W k T → Capacity w r D k J T →
      Output w r D R p μ l Y n s J T

theorem FO.stage (w r D R p μ l Y b K W : M) : Internal₁ (Stage w r D R p μ l Y b K W) := by
  intro α n hn
  unfold Stage Sub
  repeat' first | apply FO.maps | apply FO.matching | apply FO.radius | apply FO.solid |
    apply FO.capacity | apply FO.output | in_step

def WordStage (N D l K : Num A) (R p μ Y b W : M) (n : Num A) : Prop :=
  ∀ s J T, ∀ j S : Num A, Maps s n.val b → Sub J K.val → Matching p n.val s J → Sub T W →
    Solid W (rad n).val T → Size J j → Size T S → Enough N D (rad n) j S →
      Output A.w (pow2 N).val D.val R p μ l.val Y n.val s J T

theorem stage_iff (N D l K : Num A) (R p μ Y b W : M) (n : Num A) :
    WordStage N D l K R p μ Y b W n ↔
    Stage A.w (pow2 N).val D.val R p μ l.val Y b K.val W n.val := by
  constructor
  · intro f s J T k ms js ma tw rad' so cap
    obtain rfl := (radius_eq n k).1 rad'
    obtain ⟨j,S,sj,st,ok⟩ := (capacity_iff N D (rad n) J T).1 cap
    exact f s J T j S ms js ma tw so sj st ok
  · intro st s J T j S ms js ma tw so sj sz ok
    exact st s J T _ ms js ma tw ((radius_eq n _).2 rfl) so
      ((capacity_iff N D (rad n) J T).2 ⟨j,S,sj,sz,ok⟩)

theorem WordStage.back (tb : Two b) (sch : WordSchedule A μ) (mp : Maps p K.val Y)
    (fy : FuncSpace l.val b Y) (fw : FuncSpace N.val b W)
    (dp : 0 < D) (bound : rad l ≤ N) (nl : n < l)
    (next : WordStage N D l K R p μ Y b W (n+1)) :
    WordStage N D l K R p μ Y b W n := by
  intro s J T j S ms js ma tw so sj sz ok
  obtain ⟨J₀,J₁,s₀,s₁,i,h,rfl,dj,uj,k₀,k₁,si,sh,m₀,m₁,p₀,p₁,a₀,a₁⟩ :=
    ma.children tb mp fy js nl ms sj
  obtain ⟨U,V,u,v,ut,vt,d,us,vs,su,sv,e₀,e₁⟩ :=
    ok.divide dp so sz tw tb fw ((rad_mono (Num.succ_le.mpr nl)).trans bound)
  obtain ⟨dis,un⟩ := d.partition ut
  have lft := next _ _ _ _ _ m₀ k₀ a₀ (ut.trans tw) us si su e₀
  have rgt := next _ _ _ _ _ m₁ k₁ a₁ (vt.trans tw) vs sh sv e₁
  exact Output.merge (n := n) (r := pow2 N) (D := D) (l := l) sch
    dis un dj uj (vt.trans tw) us p₀ p₁ lft rgt

end IU844
