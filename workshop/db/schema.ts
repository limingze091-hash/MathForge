import { integer, sqliteTable, text, index } from "drizzle-orm/sqlite-core";
export const lessons = sqliteTable("lessons",{
  id:text("id").primaryKey(),
  author:text("author").notNull(),
  stage:text("stage").notNull(),
  lesson:text("lesson").notNull(),
  feedback:text("feedback").notNull().default(""),
  version:integer("version").notNull(),
  changed:integer("changed").notNull(),
},t=>[index("lessons_stage").on(t.stage,t.changed),index("lessons_author").on(t.author,t.changed)]);

export const researchNotes = sqliteTable("research_notes",{
  id:text("id").primaryKey(),
  author:text("author").notNull(),
  stage:text("stage").notNull(),
  body:text("body").notNull(),
  feedback:text("feedback").notNull().default(""),
  version:integer("version").notNull(),
  changed:integer("changed").notNull(),
},t=>[index("research_stage").on(t.stage,t.changed),index("research_author").on(t.author,t.changed)]);
