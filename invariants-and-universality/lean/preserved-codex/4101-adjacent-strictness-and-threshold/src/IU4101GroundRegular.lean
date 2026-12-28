import IU4101GroundCommon
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace IU4101CodedForce.Ground
open IU4102 IU4103 IU4103.Form IU4102.Native
universe u
variable {V : Type u} [Membership V V]

def Off (P G Q J X Y i x y p q : V) : Prop :=
  ∀ r s, Cone P G p r → Cone Q J q s → ¬ Common X Y i x y r s

def offF (P G Q J X Y i x y p q : Nat) : IU4102.F :=
  .all (.all (.imp (coneF (P+2) (G+2) (p+2) 1) (.imp (coneF (Q+2) (J+2) (q+2) 0)
    (.imp (commonF (X+2) (Y+2) (i+2) (x+2) (y+2) 1 0) .bot))))

theorem offS (s : Nat → V) (P G Q J X Y i x y p q : Nat) :
    sat (offF P G Q J X Y i x y p q) s ↔
      Off (s P) (s G) (s Q) (s J) (s X) (s Y) (s i) (s x) (s y) (s p) (s q) := by
  simp only [offF,Off,coneS,commonS,sat,push]

def Regular (P G Q J X Y A i : V) : Prop :=
  ∀ x y p q, x ∈ A → y ∈ A → p ∈ P → q ∈ Q → ¬ Common X Y i x y p q →
    ∃ r s, Cone P G p r ∧ Cone Q J q s ∧ Off P G Q J X Y i x y r s

def regularF (P G Q J X Y A i : Nat) : IU4102.F :=
  .all (.all (.all (.all (.imp (.mem 3 (A+4)) (.imp (.mem 2 (A+4))
    (.imp (.mem 1 (P+4)) (.imp (.mem 0 (Q+4))
      (.imp (.imp (commonF (X+4) (Y+4) (i+4) 3 2 1 0) .bot)
        (ex (ex (both (coneF (P+6) (G+6) 3 1) (both (coneF (Q+6) (J+6) 2 0)
          (offF (P+6) (G+6) (Q+6) (J+6) (X+6) (Y+6) (i+6) 5 4 1 0)))))))))))))

theorem regularS (s : Nat → V) (P G Q J X Y A i : Nat) :
    sat (regularF P G Q J X Y A i) s ↔
      Regular (s P) (s G) (s Q) (s J) (s X) (s Y) (s A) (s i) := by
  simp only [regularF,Regular,exS,andS,coneS,offS,commonS,sat,push]

variable {w a L K A B i P G T X Q J U Y p q x y : V}

theorem Off.symm (h : Off P G Q J X Y i x y p q) : Off Q J P G Y X i y x q p :=
  fun r s qr ps c => h s r ps qr c.symm

theorem Off.down (h : Off P G Q J X Y i x y p q) {r s : V}
    (fp : Frame P G) (fq : Frame Q J) (hp : p ∈ P) (hq : q ∈ Q)
    (pr : Cone P G p r) (qs : Cone Q J q s) : Off P G Q J X Y i x y r s :=
  fun t u rt su => h t u (pr.trans rt fp hp) (qs.trans su fq hq)

def Often (P G Q J X Y i x y p q : V) : Prop :=
  ∀ r s, Cone P G p r → Cone Q J q s →
    ∃ t u, Cone P G r t ∧ Cone Q J s u ∧ Common X Y i x y t u

theorem Often.symm (h : Often P G Q J X Y i x y p q) : Often Q J P G Y X i y x q p := by
  intro r s qr ps
  obtain ⟨t,u,st,ru,c⟩ := h s r ps qr
  exact ⟨u,t,ru,st,c.symm⟩

theorem Often.reach (H : ZF V) (tr : Tree w a L K A B) (ia : i ∈ a)
    (l : Side w a L K A B P G T X) (m : Side w a L K A B Q J U Y)
    (xa : x ∈ A) (ya : y ∈ A) {j : V} (ji : succ j i)
    (h : Often P G Q J X Y i x y p q) : Reach P G Q J K X Y j x y p q := by
  intro n u r s nu pr qs
  obtain ⟨t,v,rt,sv,c⟩ := h r s pr qs
  obtain ⟨k,b,r',s',kb,tr',vs',d⟩ := ((common_succ H tr ia l m xa ya rt.1 sv.1 ji).mp c).1
    n u t v nu (Cone.top l.frame rt.1) (Cone.top m.frame sv.1)
  exact ⟨k,b,r',s',kb,rt.trans tr' l.frame pr.1,sv.trans vs' m.frame qs.1,d⟩

/-- Dense agreement already gives agreement on the entire rectangle.
This is internal induction on failure, not induction on external rank. -/
theorem regular (H : ZF V) (tr : Tree w a L K A B)
    (l : Side w a L K A B P G T X) (m : Side w a L K A B Q J U Y) :
    ∀ i, i ∈ a → Regular P G Q J X Y A i := by
  classical
  obtain ⟨Bad,hBad⟩ := sep H a (fun i => ¬ Regular P G Q J X Y A i)
    (.imp (regularF 1 2 3 4 5 6 7 0) .bot)
    (push P (push G (push Q (push J (push X (push Y fun _ => A))))))
    (by intros; simp only [regularS,sat,push])
  intro i ia
  apply Classical.byContradiction
  intro fail
  obtain ⟨k,kBad,min⟩ := H.2.1 Bad (fun e => e i ((hBad i).mpr ⟨ia,fail⟩))
  obtain ⟨ka,no⟩ := (hBad k).mp kBad
  apply no
  intro x y p q xa ya hp hq nc
  apply Classical.byContradiction
  intro never
  have dense : Often P G Q J X Y k x y p q := by
    intro r s pr qs
    apply Classical.byContradiction
    intro h
    exact never ⟨r,s,pr,qs,fun t v rt sv c => h ⟨t,v,rt,sv,c⟩⟩
  apply nc
  by_cases z : void k
  · apply (common_zero H tr ka l m xa ya hp hq z).mpr
    intro b r s bw pr qs
    obtain ⟨t,v,rt,sv,c⟩ := dense r s pr qs
    have e := (common_zero H tr ka l m xa ya rt.1 sv.1 z).mp c b t v bw
      (Cone.top l.frame rt.1) (Cone.top m.frame sv.1)
    exact ⟨fun a' n => e.1 (l.hits x b r t pr.1 rt a') (n.down m.frame sv),
      fun n a' => e.2 (n.down l.frame rt) (m.hits y b s v qs.1 sv a')⟩
  by_cases sc : ∃ j, succ j k
  · obtain ⟨j,s⟩ := sc
    exact (common_succ H tr ka l m xa ya hp hq s).mpr
      ⟨dense.reach H tr ka l m xa ya s,dense.symm.reach H tr ka m l ya xa s⟩
  have il : lim k := ⟨z,sc⟩
  apply (common_limit H tr ka l m xa ya hp hq il).mpr
  intro n j u v nj nu nv
  have jk := ladderRankBelow tr.ladder nj
  have prior : Regular P G Q J X Y A j := Classical.byContradiction (fun f =>
    min j jk ((hBad j).mpr ⟨tr.height.1 k ka j jk,f⟩))
  obtain ⟨g,xg,gu⟩ := nu
  obtain ⟨h,yh,hv⟩ := nv
  apply Classical.byContradiction
  intro f
  obtain ⟨r,s,pr,qs,off⟩ := prior u v p q ((tr.branch.2 x g xg).2 n u gu)
    ((tr.branch.2 y h yh).2 n v hv) hp hq f
  obtain ⟨t,b,rt,sb,c⟩ := dense r s pr qs
  exact off t b rt sb ((common_limit H tr ka l m xa ya rt.1 sb.1 il).mp c
    n j u v nj ⟨g,xg,gu⟩ ⟨h,yh,hv⟩)

end IU4101CodedForce.Ground

