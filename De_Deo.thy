theory De_Deo
  imports Modal Refactor.Refactor_Setup
begin

locale vocab =
  fixes In :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"
    and CT :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool" (* conceived through *)
    and exists :: "'thing \<Rightarrow> \<sigma>"
    and involves :: "'thing \<Rightarrow> ('thing \<Rightarrow> \<sigma>) \<Rightarrow> bool"
    and Limits :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool"   (infix "\<prec>" 50)  (* y \<prec> x : y is limited by x*)
    and constitutes_essence :: "'nature \<Rightarrow> 'thing \<Rightarrow> bool" 
     and expresses :: "'thing \<Rightarrow> 'nature \<Rightarrow> bool"  (* mode y expresses attribute n *)                                         
    and Limits_nature :: "'nature \<Rightarrow> 'nature \<Rightarrow> bool"  (infix "\<prec>\<^sub>n" 50)
    and Det :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool" (* Det x y: x determines y*)

begin
(* helper defs *)

(* Stated in terms of primitives due to ordering constraints, read as:
   "nature_of x = {n. expresses x n \<or> (Mode x \<and> constitutes_essence n x)*)
definition nature_of :: "'thing \<Rightarrow> 'nature set" where
"nature_of x = {n.
    (In x x \<and> CT x x \<and> \<not>(\<exists>c. c \<noteq> x \<and> CT x c) \<and> constitutes_essence n x)
  \<or> ((\<exists>s. s \<noteq> x \<and> In x s \<and> CT x s) \<and> expresses x n)}"

definition shared_nature :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool" where
"shared_nature x y \<longleftrightarrow> nature_of x \<inter> nature_of y \<noteq> {}"


 
(* Spinoza's defs *)

definition Self_caused :: "'thing \<Rightarrow> bool" where (* D1 *)
"Self_caused x \<longleftrightarrow> involves x exists"

definition Finite_in_own_kind :: "'thing \<Rightarrow> bool" where (* D2 *)
"Finite_in_own_kind x \<longleftrightarrow> (\<exists>y. x \<prec> y \<and> x \<noteq> y \<and> shared_nature x y)"

definition Substance :: "'thing \<Rightarrow> bool" where (* D3 *)
  "Substance x \<longleftrightarrow> In x x \<and> CT x x \<and> \<not>(\<exists>c. c \<noteq> x \<and> CT x c)"

definition Attribute_of :: "'thing \<Rightarrow> 'nature \<Rightarrow> bool" where (* D4 *)
"Attribute_of x n \<longleftrightarrow> Substance x \<and> constitutes_essence n x" 
(* Deleuzian reading taken: what the intellect perceives of an
   essence really is what constitutes it. A6 arguably supports this. *)

definition Mode_of :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool" where (* D5: y is an affection of x *)
  "Mode_of y x \<longleftrightarrow> y \<noteq> x \<and> In y x \<and> CT y x"
definition Mode :: "'thing \<Rightarrow> bool" where
  "Mode y \<longleftrightarrow> (\<exists>x. Mode_of y x)"
lemma nature_of_char: "nature_of x = {n. Attribute_of x n \<or> (Mode x \<and> expresses x n)}"
  unfolding nature_of_def Attribute_of_def Substance_def Mode_def Mode_of_def
  by auto

definition God :: "'thing \<Rightarrow> bool" where (* D6 *)
"God x \<longleftrightarrow> Substance x \<and> (\<forall>y :: 'nature.((\<exists>c :: 'thing. Attribute_of c y)
 \<longrightarrow> Attribute_of x y) \<and> (Attribute_of x y \<longrightarrow> \<not>(\<exists>v. v \<noteq> y \<and> y \<prec>\<^sub>n v)))"
(* Missing "eternal" attributes*)

definition Compelled :: "'thing \<Rightarrow> bool" where (* D7 clause 2*)
"Compelled x \<longleftrightarrow> (\<exists>y. x \<noteq> y \<and> Det y x)"

definition Free :: "'thing \<Rightarrow> bool" where (* D7 clause 1*)
"Free x \<longleftrightarrow> Self_caused x \<and> Det x x \<and> \<not>Compelled x"

(* definition Eternity *) (* (* D7 *)
                               TODO: Figure out how to formalise this.
                               Strong exists?4] *)

definition no_shared_attributes :: "'thing \<Rightarrow> 'thing \<Rightarrow> bool" where
"no_shared_attributes x y \<longleftrightarrow> \<not>(\<exists>n. Attribute_of x n \<and> Attribute_of y n)"
(* *********** *)

end

locale Spinoza = vocab +
  assumes involves_nec: "involves x P \<Longrightarrow> \<lfloor>\<box>(P x)\<rfloor>"
    and   what_is: "\<And>x. In x x \<noteq> (\<exists>y. In x y \<and> x \<noteq> y)" (* A1 *)
    and   how_is: "\<And>x. \<not>(\<exists>y. x \<noteq> y \<and> CT x y) \<Longrightarrow> CT x x " (* A2 *)
    and   cause_effect: "Det x y \<Longrightarrow> \<lfloor>\<box>(exists x m\<rightarrow> exists y)\<rfloor>" (* A3 *)
    and   no_cause: "\<lfloor>\<lambda>w. \<not>(\<exists>y. Det y x ) \<longrightarrow> \<not> exists x w \<rfloor>" (* A3 converse *)
    and   cause_ct: "Det y x \<Longrightarrow> CT x y" (* A4 *)
    and   not_common: "\<not>shared_nature x y \<Longrightarrow> \<not> CT x y \<and> \<not> CT y x" (* A5 *)
    (* I'll see if I can get by without A6, given the strength of my D4 *)
    and   may_not_exist:"\<lfloor>\<diamond>(m\<not>(exists x))\<rfloor> \<Longrightarrow> \<not>involves x exists" (* A7 *)

begin
(* lemmas *)
lemma substance_not_mode: "Substance x \<Longrightarrow> \<not> Mode x"
  unfolding Substance_def Mode_def Mode_of_def by auto
lemma substance_nature: "Substance x \<Longrightarrow> nature_of x = {n. Attribute_of x n}"
  by (auto simp: nature_of_char substance_not_mode)
(* ****** *)
proposition P1: "Substance x \<Longrightarrow> Mode_of y x \<Longrightarrow> \<not>CT x y"
  unfolding Substance_def Mode_of_def by blast

proposition P2:
  assumes "Substance x" and "Substance y"
      and "no_shared_attributes x y"
    shows "\<not> shared_nature x y"
  using assms unfolding shared_nature_def no_shared_attributes_def by (auto simp: substance_nature)

proposition P3: "\<not> shared_nature x y \<Longrightarrow> \<not>Det x y \<and> \<not>Det y x"
  using not_common cause_ct by blast


\<comment> \<open>It seems that the rhs of the disjunction can't be proven without an additional axiom.
   We can show that a difference of modes implies inequality, but not that inequality implies
   a difference of modes when attributes are equal.\<close>
proposition P4:
  assumes "x \<noteq> y"
  shows "(\<exists>n. Attribute_of x n \<noteq> Attribute_of y n) \<or> (\<exists> c. Mode_of x c \<noteq> Mode_of y c)"
proof (cases "\<exists>n. Attribute_of x n \<noteq> Attribute_of y n")
  case True
  then show ?thesis by auto
next
  case False
  then have shared_attrs: "\<forall>n. Attribute_of x n = Attribute_of y n" by auto
  show ?thesis sorry  
qed

\<comment> \<open> I'm not sure that \<not> shared_nature x y is provable without another axiom \<close>
proposition P5:
  assumes "Substance x" and "Substance y" and "x \<noteq> y"
  shows "\<not>(shared_nature x y \<or> (\<forall>n. Attribute_of x n = Attribute_of y n))"
proof
  assume "shared_nature x y \<or> (\<forall>n. Attribute_of x n = Attribute_of y n)"
  then show False
  proof
    assume "\<forall>n. Attribute_of x n = Attribute_of y n"
    then show False using assms P4 substance_not_mode unfolding Mode_def by blast
  next
    assume "shared_nature x y"
    then have "nature_of x \<inter> nature_of y \<noteq> {}"
      unfolding shared_nature_def .
    show False using assms substance_nature P4 unfolding Substance_def nature_of_def sorry
  qed
qed

proposition P6: 
  assumes "Substance x" and "Substance y" and "x \<noteq> y" 
  shows "\<not>(Det x y) \<and> \<not>(Det y x)"
proof -
  have "\<not>(\<forall>n. Attribute_of x n = Attribute_of y n)"
    using P5 assms by simp
  then have "\<not> shared_nature x y" using P2 assms
    using P5 by blast
  then show ?thesis using P3 assms by auto
qed


corollary P6_cor:
  assumes "Substance x" and "t \<noteq> x"
  shows "\<not> Det t x"
proof
  assume "Det t x"
  then have "CT x t" by (rule cause_ct)
  with assms show False unfolding Substance_def by auto
qed

end






end
